"""Riemann–Roch tests on the genus-five permutation quotient, modulo 2, 4 and 8."""

import sys
from functools import cache
from math import comb
from pathlib import Path

from local_matrix import has_primitive_kernel

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "twentynine"))

from flint import nmod_poly
from quotient_jets import equation_and_forms

eq, _ = equation_and_forms(11)


def power(a, j, n):
    res = nmod_poly([1], a.modulus())
    while j:
        if j & 1:
            res = (res * a).truncate(n)
        a = (a * a).truncate(n)
        j //= 2
    return res


@cache
def charts(disk, mod, n):
    s = nmod_poly([0, 1], mod)
    one = nmod_poly([1], mod)
    v = nmod_poly([int(disk == 2)], mod)

    def coords(v):
        return [(s, one, v), (s, v, one), (s, v, v)][disk]

    def evalf(f, v, N):
        xs = coords(v)
        sums = nmod_poly([], mod)
        for mon, c in f.terms():
            term = nmod_poly([int(c)], mod)
            for x, j in zip(xs, mon):
                term = (term * power(x, j, N)).truncate(N)
            sums += term
        return sums

    d = [eq.derivative(2), eq.derivative(1), eq.derivative(1) + eq.derivative(2)][disk]
    assert not evalf(eq, v, 1)
    n0 = 1
    while n0 < n:
        n0 = min(2 * n0, n)
        deriv = evalf(d, v, n0)
        v -= (evalf(eq, v, n0) * deriv.inverse_series_trunc(n0)).truncate(n0)
    assert not evalf(eq, v, n)
    return coords(v)


def section_rows(m, shift, mult, u, mod):
    # The section s^(6h) has zero orders 3h, 2h, 6h.
    h = max(1, (m + mult + 2) // 3)
    weight = 6 * h
    mons = [
        (a, b, (weight - a - 2 * b) // 3)
        for a in range(11)
        for b in range(weight // 2 + 1)
        if weight >= a + 2 * b and (weight - a - 2 * b) % 3 == 0
    ]
    conditions = [3 * h - m, 2 * h + m, 6 * h]
    assert all(n >= 0 for n in conditions)
    deg = 11 * h
    assert len(mons) == deg - 4
    allrows = []
    for disk, (k, e) in enumerate(zip(conditions, [2, 3, 1])):
        displace = mult if disk == shift else 0
        base = k - displace
        assert base >= 0
        need = k + (mod.bit_length() if displace else 0)
        n = need * e
        if n == 0:
            continue
        xs = charts(disk, mod, n)

        powers = [
            {j: power(x, j, n) for j in {mon[i] for mon in mons}}
            for i, x in enumerate(xs)
        ]

        cols = []
        for mon in mons:
            f = (
                (powers[0][mon[0]] * powers[1][mon[1]]).truncate(n) * powers[2][mon[2]]
            ).truncate(n)
            assert all(not f[i] for i in range(n) if i % e)
            cols.append([int(f[i * e]) for i in range(need)])
        rows = list(map(list, zip(*cols)))
        allrows += rows[:base]
        for j in range(displace):
            allrows.append(
                [
                    sum(
                        comb(i, j) * u ** (i - j) * col[base + i]
                        for i in range(j, need - base)
                    )
                    % mod
                    for col in cols
                ]
            )
    assert len(allrows) == deg
    return allrows


def principal(m, disk=-1, multiplicity=0, parameter=0, modulus=8):
    rows = section_rows(m, disk, multiplicity, parameter, modulus)
    return has_primitive_kernel(rows, modulus)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert [principal(11, modulus=q) for q in (2, 4)] == [True, False]
    assert [principal(22, modulus=q) for q in (4, 8)] == [True, False]
    for disk in range(3):
        for parameter, multiplicity in ((2, 2), (6, 2), (4, 1)):
            # Both candidates for the formal group digit must be excluded.
            for m in (0, 22):
                assert not principal(m, disk, multiplicity, parameter), (
                    disk,
                    parameter,
                    multiplicity,
                    m,
                )
    print("F_11: all three disks contain exactly their known rational point.")


if __name__ == "__main__":
    verify()
