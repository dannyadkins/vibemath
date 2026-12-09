"""Exclude every nonrational tangency on the rational quadratic graphs with leading coefficient ±1."""

from functools import cache
from math import gcd

from flint import fmpz, nmod_poly


def coefficient_pool(bound):
    return [
        (u, v)
        for v in range(1, bound + 1)
        for u in range(-bound, bound + 1)
        if gcd(u, v) == 1
    ]


def residue(pair, q):
    u, v = pair
    return None if v % q == 0 else u * pow(v, -1, q) % q


@cache
def gcd_degree(p, q, a, b, c):
    x = nmod_poly([0, 1], q)
    g = a * x**2 + b * x + c
    f = x**p + g**p - 1
    u = x ** (p - 1) + g ** (p - 1) * g.derivative()
    assert f.derivative() == (p % q) * u
    return f.gcd(u).degree()


def search(p, a):
    # H <= 4 * 12^(4/(p-6)). Work with exact integers.
    bound = 4
    while (bound + 1) ** (p - 6) <= 4 ** (p - 6) * 12**4:
        bound += 1
    pool = coefficient_pool(bound)
    initial = [residue(pair, p) for pair in pool]
    cases = [
        (i, j)
        for i, b in enumerate(initial)
        for j, c in enumerate(initial)
        if b is None
        or c is None
        or (
            ((b + 1) ** 2 - 4 * a * (c - 1)) % p == 0
            and ((b + a + 1) ** 2 + 2 * a - a * a) % p == 0
        )
    ]
    count = len(cases)
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if not cases:
            break
        rs = [residue(pair, q) for pair in pool]
        cases = [
            (i, j)
            for i, j in cases
            if rs[i] is None
            or rs[j] is None
            or gcd_degree(p, q, a % q, rs[i], rs[j]) >= 2
        ]
    assert not cases, (p, a, [(pool[i], pool[j]) for i, j in cases[:10]])
    return count


def check_reduction(p):
    """Exhaust the residue calculation independently at small primes."""
    for a in range(1, p):
        for b in range(p):
            for c in range(p):
                degree = gcd_degree(p, p, a, b, c)
                if degree >= 2:
                    assert ((b + 1) ** 2 - 4 * a * (c - 1)) % p == 0
                    assert ((b + a + 1) ** 2 + 2 * a - a * a) % p == 0
                if degree >= 3:
                    assert b == c == 0 and (4 * a + 1) % p == 0


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 5**47 > 4**47 * 12**4
    assert 29**20 > 6**20 * 24**6
    # At p >= 163 and H <= 4 the two congruences cannot both hold.
    for u, v in coefficient_pool(4):
        assert 0 < (u + 2 * v) ** 2 + v * v < 163
        assert 0 < abs(u**2 - 3 * v * v) < 163
    for p in (11, 13, 17):
        check_reduction(p)
    total = {1: 0, -1: 0}
    for p in range(11, 163):
        if not fmpz(p).is_prime():
            continue
        for a in total:
            count = search(p, a)
            if count:
                print(f"p={p}, a={a}, pairs before auxiliary reductions={count}")
            total[a] += count
    assert total == {1: 189493, -1: 206166}
    print("All candidate pairs excluded.", total)


if __name__ == "__main__":
    main()
