"""Periodic quadratic-character test for every degree-five residue divisor."""

import argparse
from functools import cache
from itertools import product
from math import gcd

import selmer_sieve as sieve
from cubic_period import MODULUS, projection_norms, symbols
from uniform_units import log_values, project_digits

MODULUS_ALL = 52080
PLACES = [((1, q), 1) for q in ((0, 1, 1), (1, 0, 1), (1, 1, 0))] + [
    ((2, (2, 3, 1)), 2)
]


def representative(r, modulus):
    return r if r >= 11 else r + modulus


def configure(p):
    sieve.P = p
    sieve.G = p // 2
    sieve.simple_columns.cache_clear()
    sieve.columns.cache_clear()


def small_divisors(d):
    for mult in product(*(range(d // e + 1) for _, e in PLACES)):
        if sum(e * m for (_, e), m in zip(PLACES, mult)) == d:
            yield [(pt, m) for (pt, _), m in zip(PLACES, mult) if m]


@cache
def standard_ok(p):
    configure(p)
    values = [0] + [
        sum(int((p - 2 * i) % k == 0) << j for j, k in enumerate((1, 3, 5)))
        for i in range(1, p // 2 + 1)
    ]
    disks = list(small_divisors(5))
    assert len(disks) == 34
    for disk in disks:
        for shallow in (True, False):
            columns = [
                project_digits(c, values, 3)
                for pt, m in disk
                for c in sieve.columns(pt, m, shallow)
            ]
            if len(sieve.basis(columns)) != 5:
                return False
    return True


@cache
def padding(r, d):
    """Union of the first-digit images at all degree-d small reference divisors."""
    if d == 0:
        return {0}
    p = representative(r, 120)
    configure(p)
    values = log_values(p)
    union = set()
    for disk in small_divisors(d):
        space = {0}
        for pt, m in disk:
            for c in sieve.columns(pt, m, True):
                col = project_digits(c, values, 5)
                space |= {v ^ col for v in space}
        union.update(space)
    return union


@cache
def residue_roots(n):
    assert sieve.MODULI[n] == MODULUS[n]
    F = sieve.field(n)
    roots = []
    for x in range(2, 1 << n):
        orbit = {F.power(x, 1 << i) for i in range(n)}
        if len(orbit) == n and x == min(orbit):
            roots.append(x)
    assert len(roots) == {3: 2, 4: 3, 5: 6}[n]
    return roots


@cache
def large_ok(n, r):
    period = {3: 840, 4: 240, 5: 1860}[n]
    p = representative(r, period)
    pad = padding(p % 120, 5 - n)
    for x, digit in product(residue_roots(n), range(1 << n)):
        norms = projection_norms(p % (2 * ((1 << n) - 1)), x, digit, n)
        value = 0
        for block, norm in enumerate(norms):
            ordinary1, u1, ordinary3, u3, u5 = symbols(norm, p)
            mask = ordinary1 | ordinary3 << 1 | u1 << 2 | u3 << 3 | u5 << 4
            value |= mask << (5 * block)
        if value in pad:
            return False
    return True


def passes(p):
    return (
        standard_ok((p % 240) + 240)
        and large_ok(4, p % 240)
        and large_ok(3, p % 840)
        and large_ok(5, p % 1860)
    )


def audit(p):
    configure(p)
    for func in (sieve.places, sieve.offset):
        func.cache_clear()
    values = log_values(p)
    for n in (3, 4, 5):
        for pt in sieve.places(n):
            for digit in range(1 << n):
                norms = projection_norms(p % (2 * ((1 << n) - 1)), pt[1][0], digit, n)
                bits = 0
                for k, q in enumerate(norms):
                    a, u, b, v, w = symbols(q, p)
                    bits |= (a | b << 1 | u << 2 | v << 3 | w << 4) << (5 * k)
                assert bits == project_digits(sieve.offset(pt, digit), values, 5), (
                    p,
                    n,
                    pt,
                    digit,
                )
    print("Compared each larger-place lift with local squareclasses at", p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--audit",
        type=int,
        choices=(11, 131, 251),
        help="compare all larger-place symbol values at one exponent",
    )
    args = parser.parse_args()
    if args.audit:
        audit(args.audit)
    classes = [r for r in range(MODULUS_ALL) if gcd(r, MODULUS_ALL) == 1]
    accepted = [r for r in classes if passes(r)]
    assert standard_ok(11) and large_ok(3, 11) and large_ok(4, 11) and large_ok(5, 11)
    assert accepted == [r for r in classes if r % 120 == 11 and r % 7 != 1]
    assert len(accepted) == 300 and len(classes) == 11520
    print(
        len(accepted),
        "of",
        len(classes),
        "degree-five classes pass; first classes",
        accepted[:20],
    )
