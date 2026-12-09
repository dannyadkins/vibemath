"""Refine the degree-18 and degree-19 symmetric-power census on F_29."""

import argparse
from collections import Counter
from functools import cache

import selmer_sieve as sieve
from closed_disks import forced_projection, joint_system, possible_log_digits

LAST_DISK = (
    ((1, (0, 1, 1)), 1),
    ((1, (1, 0, 1)), 1),
    ((1, (1, 1, 0)), 1),
    ((2, (2, 3, 1)), 2),
    ((4, (2, 15, 1)), 1),
    ((4, (8, 3, 1)), 1),
    ((4, (9, 14, 1)), 1),
)


@cache
def transposition_orbit(place, k):
    """Return the Frobenius orbit of places and the geometric stabilizer size."""
    n, xyz = place
    field = sieve.field(n)
    a, b = (k + 1) % 3, (k + 2) % 3
    swapped = list(xyz)
    swapped[a], swapped[b] = swapped[b], swapped[a]
    pivot = next(value for value in reversed(swapped) if value)
    scaled = tuple(field.product(x, field.power(pivot, -1)) for x in swapped)
    least = min(tuple(field.power(x, 1 << i) for x in scaled) for i in range(n))
    return frozenset((place, (n, least))), 2 if scaled == xyz else 1


def transposition_fibers(divisor, k):
    padding = dict(divisor)
    seen = set()
    dimension = 0
    for place, _ in divisor:
        if place in seen:
            continue
        orbit, stabilizer = transposition_orbit(place, k)
        seen.update(orbit)
        copies = min(padding.get(pt, 0) for pt in orbit) // stabilizer
        if copies:
            for pt in orbit:
                padding[pt] -= copies * stabilizer
            degree = len(orbit) * place[0] * copies * stabilizer
            assert degree % 2 == 0
            dimension += degree // 2
    return dimension, [(pt, m) for pt, m in padding.items() if m]


def paired_projection(value, k):
    g = sieve.G
    mask = (1 << g) - 1
    digits = [(value >> (j * g)) & mask for j in range(3)]
    return digits[k] | ((digits[(k + 1) % 3] ^ digits[(k + 2) % 3]) << g)


def forced_transposition(divisor, k, masks, direction):
    dimension, padding = transposition_fibers(divisor, k)
    if not dimension or any(pt[0] > 2 for pt, _ in padding):
        return None
    shallow_zero = all(not (m & (1 << k)) and m.bit_count() % 2 == 0 for m in masks)
    for shallow in (True, False):
        cols = [
            paired_projection(v, k)
            for pt, multiplicity in divisor
            for v in sieve.columns(pt, multiplicity, shallow)
        ]
        directions = (
            [] if shallow and shallow_zero else [direction, direction << sieve.G]
        )
        if (
            len(cols) + len(directions) - len(sieve.basis(cols + directions))
            != dimension
        ):
            return None
    return sum(pt[0] * m for pt, m in padding)


def classify(divisor, degree, direction):
    masks = possible_log_digits(*joint_system(divisor), direction)
    assert masks
    profiles = [forced_projection(divisor, k, direction) for k in range(3)]
    allowed = []
    for mask in masks:
        padding = []
        for k, profile in enumerate(profiles):
            if profile is None:
                continue
            needs_zero, pad = profile
            if not needs_zero or not (mask & (1 << k)):
                padding.append(pad)
        allowed.append(padding)
    if all(any(pad or degree % 2 for pad in pads) for pads in allowed):
        return "excluded"
    for k in range(3):
        pad = forced_transposition(divisor, k, masks, direction)
        if pad is not None:
            return "excluded" if pad or degree % 2 else "transposition"
    return "transposition" if all(allowed) else "unresolved"


def certify(degree, direction):
    assert sieve.effective_count(degree) == (1 << (degree + 1)) - 1
    survivors = sieve.check(degree, direction)
    counts = Counter()
    for divisor in survivors:
        result = classify(divisor, degree, direction)
        counts[result] += 1
        if result == "unresolved":
            assert degree == 19 and tuple(divisor) == LAST_DISK
    assert counts == (
        {"excluded": 12, "transposition": 133}
        if degree == 18
        else {"excluded": 66, "unresolved": 1}
    ), counts
    print(degree, "refined", dict(counts), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("degrees", type=int, nargs="*")
    degrees = parser.parse_args().degrees or [18, 19]
    if any(d not in (18, 19) for d in degrees):
        parser.error("supported degrees are 18 and 19")
    direction = sieve.selmer_line()
    assert sieve.P == 29 and sieve.G == 14 and direction == 8790
    sieve.controls()
    for d in degrees:
        certify(d, direction)
