"""Refine the degree-16 and degree-17 closed-point census at exponent 29."""

import argparse
from collections import Counter

import selmer_sieve as sieve


def joint_system(divisor):
    offset = 0
    columns = []
    for place, multiplicity in divisor:
        if place[0] > 2 and multiplicity % 2:
            offset ^= sieve.offset(place)
        columns.extend(sieve.columns(place, multiplicity, True))
    return offset, columns


def possible_log_digits(offset, columns, direction):
    """Three-bit masks of global log digits compatible with a common lift."""
    span = sieve.basis(columns)
    allowed = []
    for mask in range(8):
        target = offset
        for k in range(3):
            if mask & (1 << k):
                target ^= direction << (sieve.G * k)
        if not sieve.remainder(target, span):
            allowed.append(mask)
    return allowed


def forced_projection(divisor, k, direction):
    """Return (first digit must vanish, cusp padding degree) for a fiber test."""
    mult, dimension, padding, _ = sieve.quotient_fibers(divisor, k)
    if any(q[1] not in (-1, 0) for q in padding):
        return None
    for shallow in (True, False):
        cols = [
            v for q, m in mult.items() for v in sieve.quotient_columns(q, m, shallow)
        ]
        span = sieve.basis(cols)
        if len(cols) - len(span) != dimension:
            return None
        contains_direction = not sieve.remainder(direction, span)
        if shallow:
            needs_zero = contains_direction
        elif contains_direction:
            return None
    return needs_zero, sum(q[0] * m for q, m in padding.items())


def certify(degree, direction):
    unresolved = sieve.check(degree, direction)
    assert len(unresolved) == {16: 27, 17: 3}[degree]
    conclusions = Counter()
    for divisor in unresolved:
        offset, columns = joint_system(divisor)
        masks = possible_log_digits(offset, columns, direction)
        assert masks
        profiles = [forced_projection(divisor, k, direction) for k in range(3)]
        if degree == 16:
            assert sum(profile == (False, 0) for profile in profiles) == 1
            conclusions["one full hyperelliptic projection"] += 1
        else:
            assert masks == [0, 3, 5, 6]
            assert profiles == [(True, 1)] * 3
            assert all(any(mask & (1 << k) == 0 for k in range(3)) for mask in masks)
            if divisor[0] == ((1, (0, 1, 1)), 1):
                print(
                    "Lean representative, offset and columns:",
                    offset,
                    columns,
                    flush=True,
                )
            conclusions["contains a cusp"] += 1
    print(degree, dict(conclusions), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("degrees", type=int, nargs="*")
    degrees = parser.parse_args().degrees or [16, 17]
    if any(d not in (16, 17) for d in degrees):
        parser.error("supported degrees are 16 and 17")
    direction = sieve.selmer_line()
    assert sieve.P == 29 and sieve.G == 14 and direction == 8790
    sieve.controls()
    for degree in degrees:
        certify(degree, direction)
