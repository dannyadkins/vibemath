"""Bound common vanishing of Chabauty differentials on the permutation quotient."""

import argparse
from itertools import permutations, product
from math import comb

from flint import fmpz_mpoly_ctx, fmpq, nmod_mat, nmod_poly

Q = 5
# Exponent: (number of F_5 points, maximum total vanishing, rational-point bound).
EXPECTED = {
    29: (6, 5, 12),
    31: (4, 5, 10),
    41: (6, 8, 16),
    43: (6, 8, 16),
    47: (6, 9, 18),
    53: (6, 11, 20),
}


def equation_and_forms(p):
    ctx = fmpz_mpoly_ctx.get(("s", "b", "c"))
    s, b, c = ctx.gens()
    newton = [3, s, s * s - 2 * b]
    complete = [s**0, s, s * s - b]
    for j in range(3, p + 1):
        for sequence in (newton, complete):
            sequence.append(s * sequence[-1] - b * sequence[-2] + c * sequence[-3])
    groups = {}
    for a in range(1, p):
        for v in range(a + 1, p):
            w = p - a - v
            if w <= v:
                break
            key = min(y * pow(x, -1, p) % p for x, y, z in permutations((a, v, w)))
            i, j = w - a - 2, v - a - 1
            schur = complete[i] * complete[j]
            if j:
                schur -= complete[i + 1] * complete[j - 1]
            groups.setdefault(key, []).append(c ** (a - 1) * schur)
    return newton[-1], groups


def shu_rank_bound(p, r):
    ratio = pow(r, r, p * p) * pow(r + 1, -(r + 1), p * p) % (p * p)
    quotient, rem = divmod(pow(ratio, p - 1, p * p) - 1, p)
    assert not rem
    value = quotient * 2 * r * pow(r + 1, -3, p) % p
    character = 1 if pow(value, (p - 1) // 2, p) == 1 else -1
    numerator = p - 7 + 2 * character if p % 4 == 1 else p - 9 - 2 * character
    assert numerator % 4 == 0
    return numerator // 4


def jet_rows(equation, groups, point, length, q=Q):
    fixed = next(i for i, v in enumerate(point) if v)
    dep = next(i for i in range(3) if i != fixed and equation.derivative(i)(*point) % q)
    free = 3 - fixed - dep
    e = {(0, 1, 0): 2, (0, 0, 1): 3}.get(point, 1)
    precision = e * length
    t = nmod_poly([0, 1], q)
    coords = [nmod_poly([v], q) for v in point]
    coords[free] += t

    def evaluate(form):
        value = nmod_poly([], q)
        for monomial, coefficient in form.terms():
            term = nmod_poly([int(coefficient)], q)
            for x, exponent in zip(coords, monomial):
                term = (term * x ** int(exponent)).truncate(precision)
            value += term
        return value

    inverse = pow(int(equation.derivative(dep)(*point)), -1, q)
    for i in range(1, precision):
        coords[dep] -= int(evaluate(equation)[i]) * inverse * t**i
    assert not evaluate(equation)
    rows = {}
    for key, forms in groups.items():
        values = [evaluate(form) for form in forms]
        assert all(
            not value[i] for value in values for i in range(precision) if (i + 1) % e
        )
        rows[key] = [
            [int(value[i]) for value in values] for i in range(e - 1, precision, e)
        ]
    return rows


def distributions(total, size):
    if size == 1:
        yield (total,)
    else:
        for n in range(total + 1):
            for tail in distributions(total - n, size - 1):
                yield (n, *tail)


def verify(p):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert all(fmpq.bernoulli(i).numerator % p for i in range(2, p - 2, 2))
    equation, groups = equation_and_forms(p)
    points = [
        (1, b, c) for b, c in product(range(Q), repeat=2) if equation(1, b, c) % Q == 0
    ]
    infinity = [(0, 1, 0), (0, 0, 1)] + [(0, k, k) for k in range(1, Q)]
    points += [pt for pt in infinity if equation(*pt) % Q == 0]
    caps = {k: shu_rank_bound(p, k) for k in groups}
    full = {k: v for k, v in groups.items() if len(v) > caps[k]}
    total = min(caps[k] for k in full)
    assert len(points) == EXPECTED[p][0] and total == EXPECTED[p][1]
    length = total + 1
    jets = [jet_rows(equation, full, pt, length) for pt in points]
    checked = 0
    for orders in distributions(length, len(points)):
        for k in full:
            rows = [row for block, n in zip(jets, orders) for row in block[k][:n]]
            if nmod_mat(rows, Q).rank() > caps[k]:
                break
        else:
            raise AssertionError(("unexcluded vanishing divisor", orders))
        checked += 1
    assert checked == comb(length + len(points) - 1, len(points) - 1)
    bound = len(points) + total + total // (Q - 2)
    assert bound == EXPECTED[p][2]
    print(p, "distributions checked", checked, "rational-point upper bound", bound)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int, choices=sorted(EXPECTED))
    verify(parser.parse_args().prime)
