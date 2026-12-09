"""Recover ordered degree-16, 18 and 19 reductions from cyclotomic characters."""

from collections import defaultdict
from functools import cache
from itertools import product

import numpy as np
from flint import nmod_mat, nmod_poly

Q = 59
T = nmod_poly([0, 1], Q)
PHI6 = T**2 - T + 1
SAMPLES = [pow(4, i, Q) for i in range(1, 29)]
assert len(set(SAMPLES)) == 28 and 1 not in SAMPLES


@cache
def interpolation(degree):
    k = degree + 1
    rows = [[pow(x, i, Q) for i in range(k)] for x in SAMPLES]
    inverse = nmod_mat(rows[:k], Q).inv()
    tail = nmod_mat(rows[k:], Q) * inverse
    return np.array(inverse.tolist(), dtype=np.int64), np.array(
        tail.tolist(), dtype=np.int64
    )


@cache
def vectors(n, zeros):
    choices = (-1, 0, 1) if zeros else (-1, 1)
    rows = [v for v in product(choices, repeat=n) if v.count(0) <= zeros]
    return np.array(rows, dtype=np.int64).reshape(len(rows), n)


def reconstruct(degree, sample_weights, zeros):
    """Monic polynomials with nonzero endpoints and the allowed sample ratios.

    Normalize the common nonzero scalar to one during interpolation, then
    restore monicity. The first three unused values join two interpolation
    halves. All remaining sample values are checked on every matching pair.
    """
    k = degree + 1
    inverse, tail = interpolation(degree)
    weights = np.array(sample_weights, dtype=np.int64)
    reciprocals = np.array([pow(int(w), -1, Q) for w in weights[k:]])
    checks = tail * weights[:k] * reciprocals[:, None] % Q
    split = k // 2
    left, right = vectors(split, zeros), vectors(k - split, zeros)
    first = left @ checks[:, :split].T % Q
    second = right @ checks[:, split:].T % Q
    base = np.array([1, Q, Q**2])
    buckets = defaultdict(list)
    for j, key in enumerate(second[:, :3] @ base):
        buckets[int(key)].append(j)
    found = set()
    for match in product((-1, 0, 1) if zeros else (-1, 1), repeat=3):
        keys = ((np.array(match) - first[:, :3]) % Q) @ base
        for i, key in enumerate(keys):
            for j in buckets.get(int(key), ()):
                start = np.concatenate([left[i], right[j]])
                end = (first[i] + second[j]) % Q
                if np.count_nonzero(start == 0) + np.count_nonzero(end == 0) > zeros:
                    continue
                if not np.all((end == 0) | (end == 1) | (end == Q - 1)):
                    continue
                coeff = inverse @ (start * weights[:k]) % Q
                if coeff[0] and coeff[-1]:
                    monic = tuple(map(int, coeff * pow(int(coeff[-1]), -1, Q) % Q))
                    found.add(monic)
    return found


def check_transpositions():
    for b in range(10):
        a = 9 - b
        template = (T - 1) ** a * PHI6**b
        found = reconstruct(template.degree(), [int(template(x)) for x in SAMPLES], a)
        assert found == {tuple(map(int, template.coeffs()))}
    print("All ten padded transposition patterns have a unique monic polynomial.")


def possible_fermat_ratios(coeff, cusps):
    polynomial = nmod_poly(list(coeff), Q)
    count = 0
    for factor, multiplicity in polynomial.factor()[1]:
        value = (pow(T, 29, factor) - 1) % factor
        if not value:
            assert factor.degree() == 1
            count += multiplicity
        elif pow(value, (Q ** factor.degree() - 1) // 29, factor) != 1:
            return False
    return count == cusps


def check_nineteen():
    for a, b in ((1, 8), (3, 5), (5, 2)):
        template = (T - 1) ** a * PHI6**b
        survivors = []
        for z in range(19 // 3 + 1):
            for x in range(z, 20):
                for y in range(x, 20 - x - z):
                    degree = 19 - x - y
                    if degree - z == 1:
                        # Every rational projective point at 59 is a cusp.
                        continue
                    weights = [pow(v, a - x, Q) * int(template(v)) % Q for v in SAMPLES]
                    for coeff in reconstruct(degree, weights, z):
                        if possible_fermat_ratios(coeff, z):
                            survivors.append((z, x, y, coeff))
        assert survivors == [(a, a, a, tuple(map(int, template.coeffs())))]
        print("Degree 19, cusp multiplicity", a, "has a unique monic polynomial.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_transpositions()
    check_nineteen()
