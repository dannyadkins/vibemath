"""Verify two-adic interpolation on the permutation quotients at 13 and 29."""

import sys
from itertools import product
from pathlib import Path

from flint import fmpq, nmod_mat

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "twentynine"))
from quotient_jets import distributions, equation_and_forms, jet_rows, shu_rank_bound


def valuation(n):
    return (n & -n).bit_length() - 1


def cutoff(m):
    if m == 0:
        return 0
    limit = m
    n = m + 1
    while 2 ** (n - m) <= n:
        if any(n - i + valuation(i) <= valuation(n) for i in range(1, m + 1)):
            limit = n
        n += 1
    return limit


def verify(p):
    equation, groups = equation_and_forms(p)
    assert all(fmpq.bernoulli(i).numerator % p for i in range(2, p - 2, 2))
    points = [
        (1, b, c) for b, c in product(range(2), repeat=2) if not equation(1, b, c) % 2
    ]
    points += [x for x in [(0, 1, 0), (0, 0, 1), (0, 1, 1)] if not equation(*x) % 2]
    if p == 13:
        assert points == [(1, 0, 1), (0, 1, 0), (0, 0, 1)]
        cases = [(0, 0, 2), (0, 1, 1)]
        cap = 1
    else:
        assert p == 29 and points == [(0, 1, 0), (0, 0, 1), (0, 1, 1)]
        cases = list(distributions(5, 3))
        assert len(cases) == 21
        cap = 4
    assert shu_rank_bound(p, 2) == (1 if p == 13 else 6)
    if p == 29:
        quotient = (pow(4 * pow(27, -1, p * p) % (p * p), p - 1, p * p) - 1) // p
        split_test = 12 * quotient % p
        assert split_test and pow(split_test, (p - 1) // 2, p) == 1
    forms = {2: groups[2]}
    length = max(cutoff(m) for case in cases for m in case)
    jets = []
    for point in points:
        eq, block = equation, forms
        if point == (0, 1, 1):
            # Fix the weight-one ratio c/b, a weight-one slice also at two.
            _, b, c = equation.context().gens()
            eq = equation.compose(b, c, c)
            block = {2: [f.compose(b, c, c) for f in forms[2]]}
            point = (1, 0, 1)
        jets.append(jet_rows(eq, block, point, length, 2)[2])
    for case in cases:
        assert sum(case) > cap
        rows = [row for table, m in zip(jets, case) for row in table[: cutoff(m)]]
        assert nmod_mat(rows, 2).rank() == len(rows), (p, case)
    print(p, len(cases), "distributions excluded by interpolation")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify(13)
    verify(29)
