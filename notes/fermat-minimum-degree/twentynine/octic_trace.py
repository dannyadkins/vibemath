"""Enumerate the trace ball for octic coefficient height at most 3^29."""

from fractions import Fraction
from math import gcd, isqrt

import numpy as np
from flint import fmpz, fmpz_poly, nmod_mat
from octic_descent import check_classes, circular_units, conjugates
from octic_equation import lucas_polynomial


def trace_constant(minimal, degree=8):
    # Isolate all fourteen roots in disjoint rational intervals of length 1/1000.
    def sign(k):
        value = sum(int(minimal[j]) * k**j * 1000 ** (14 - j) for j in range(15))
        assert value != 0
        return value > 0

    signs = [sign(k) for k in range(4001)]
    intervals = [
        (Fraction(k, 1000), Fraction(k + 1, 1000))
        for k in range(4000)
        if signs[k] != signs[k + 1]
    ]
    assert len(intervals) == 14 and all(l > 0 and not l <= 1 <= r for l, r in intervals)
    maximum = 0
    for m, b in [(0, 0), (degree, 0), (0, degree)]:
        total = 0
        for left, right in intervals:
            distance = min(abs(1 - left), abs(1 - right))
            bound = sum(right**k for k in range(degree + 1)) / (left**m * distance**b)
            scaled = 100**29 * bound**2
            total += 1 + int(fmpz(scaled.numerator // scaled.denominator).root(29))
        maximum = max(maximum, total)
    # Each sum is strictly below maximum/100; the trace is an integer.
    return (9 * maximum - 1) // 100


def short_vectors(bound):
    """Exact Schur-complement pruning of 29*sum(x_i^2)-2*sum(x_i)^2."""
    limit = isqrt(3 * bound // 29)
    allowed = range(-limit, limit + 1)

    def collect(rows, sums, squares):
        k = rows.shape[1] + 1
        groups, group_sums, group_squares = [], [], []
        for x in allowed:
            total, norm = sums + x, squares + x * x
            ok = 29 * ((2 * k + 1) * norm - 2 * total**2) <= (2 * k + 1) * bound
            if np.any(ok):
                block = np.empty((np.count_nonzero(ok), k), dtype=np.int8)
                block[:, :-1] = rows[ok]
                block[:, -1] = x
                groups.append(block)
                group_sums.append(total[ok])
                group_squares.append(norm[ok])
        if not groups:
            return
        rows = np.concatenate(groups)
        if k == 14:
            yield rows
        else:
            sums, squares = np.concatenate(group_sums), np.concatenate(group_squares)
            for start in range(0, len(rows), 8192):
                batch = slice(start, start + 8192)
                yield from collect(rows[batch], sums[batch], squares[batch])

    yield from collect(
        np.empty((1, 0), dtype=np.int8),
        np.zeros(1, dtype=np.int64),
        np.zeros(1, dtype=np.int64),
    )


def evaluate_basis(q, root, basis):
    points = conjugates(q, root)
    return np.array([[int(f(x)) % q for x in points] for f in basis], dtype=np.int64)


def search(degree=8):
    check_classes(degree)
    t = fmpz_poly([0, 1])
    minimal = fmpz_poly(list(reversed(lucas_polynomial().coeffs())))
    bound = trace_constant(minimal, degree)
    if degree == 8:
        assert bound <= 215
        bound = 215  # Preserve the original independently counted ball.
    basis = [2 - t * unit for unit in circular_units()]
    mod59 = evaluate_basis(59, 4, basis)
    character = np.array([pow(x, 29, 59) for x in range(59)])
    mod233 = evaluate_basis(233, 37, basis)
    points = conjugates(233, 37)
    interpolation = nmod_mat([[pow(x, k, 233) for k in range(14)] for x in points], 233)
    high = np.array(interpolation.inv().tolist(), dtype=np.int64)[degree + 1 :, :].T
    powers = np.array([pow(x, 29, 233) for x in range(233)])
    factors = {
        (m, b): t**m * (1 - t) ** b
        for m in range(degree + 1)
        for b in range(degree + 1 - m)
    }
    filters = {
        mb: np.array([int(f(x)) % 233 for x in points])[:, None] * high % 233
        for mb, f in factors.items()
    }
    total = uniform = small_degree = 0
    primitive = set()
    for rows in short_vectors(bound):
        total += len(rows)
        signs = character[(rows @ mod59) % 59]
        ok = (signs[:, 0] != 0) & (signs == signs[:, :1]).all(axis=1)
        rows = rows[ok]
        uniform += len(rows)
        if not len(rows):
            continue
        values = powers[(rows @ mod233) % 233]
        for mb, matrix in filters.items():
            for vector in rows[((values @ matrix % 233) == 0).all(axis=1)]:
                alpha = sum(
                    (int(c) * f for c, f in zip(vector, basis, strict=True)),
                    fmpz_poly([]),
                )
                S = (alpha**29 % minimal) * factors[mb] % minimal
                if S.degree() > degree or S[0] <= 0:
                    continue
                small_degree += 1
                h = tuple(int(S[k]) for k in range(degree, -1, -1))
                if max(map(abs, h)) <= 3**29 and gcd(*h) == 1:
                    primitive.add(h)
    u = fmpz_poly([0, 1])
    expected = {
        tuple(map(int, (u ** (degree - b) * (u - 1) ** b).coeffs()))
        for b in range(degree + 1)
    }
    if degree == 8:
        assert (total, uniform, small_degree) == (4082993, 314, 27)
    else:
        assert (bound, total, uniform, small_degree) == (231, 6730759, 512, 40)
    assert primitive == expected
    return total, uniform, small_degree, len(primitive)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for degree in (8, 9):
        print(degree, search(degree), flush=True)
