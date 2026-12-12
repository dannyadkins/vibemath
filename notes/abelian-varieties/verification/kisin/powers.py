"""Finite tests for the trace proof of Theorem 8. All arithmetic is integral."""
from itertools import combinations, product
from math import prod

import numpy as np


def generators(n):
    return (np.diag(np.arange(n - 1, -n, -2)), np.diag(np.arange(1, n), 1),
            np.diag(np.arange(n - 1, 0, -1), -1))


def projector(n, p):
    h, x, y = generators(n)
    d = int((x @ y).trace())
    assert 2 * d == int((h @ h).trace()) == n * (n * n - 1) // 3
    a, b = pow(2 * d, -1, p), pow(d, -1, p)

    def project(z):
        return (a * (h @ z).trace() * h + b * (y @ z).trace() * x
                + b * (x @ z).trace() * y) % p

    for z in (h, x, y):
        assert np.array_equal(project(z), z % p)
    for j in range(1, n):
        unit = np.zeros((n, n), dtype=int)
        unit[j - 1, j] = 1
        # Coefficient of B(E_{j-1,j}) in the monomial basis.
        assert np.array_equal(project(unit), (b * (n - j) * x) % p)
    return project


def subspaces(n, s, p):
    """Every s-plane in F_p^n, in echelon form, with its annihilator."""
    eye = np.eye(n, dtype=int)
    for piv in combinations(range(n), s):
        free = [j for j in range(n) if j not in piv]
        slots = [(i, j) for i, c in enumerate(piv) for j in free if c < j]
        for values in product(range(p), repeat=len(slots)):
            u = eye[list(piv)].copy()
            for (i, j), a in zip(slots, values):
                u[i, j] = a
            v = eye[free].copy()
            v[:, list(piv)] = -u[:, free].T
            assert not np.any((v @ u.T) % p)
            yield u.T, v


def preserves_top(project, u, v, p):
    # Maps with image in W and killing W are spanned by column times row.
    for col, row in product(u.T, v):
        z = project(np.outer(col, row))
        if np.any((v @ z) % p) or np.any((z @ u) % p):
            return False
    return True


def flags(n, p):
    project = projector(n, p)
    total, compatible = 0, 0
    for s in range(1, n):
        count = 0
        for u, v in subspaces(n, s, p):
            count += 1
            compatible += int(preserves_top(project, u, v, p))
        assert count == prod(p**n - p**i for i in range(s)) // prod(
            p**s - p**i for i in range(s))
        total += count
    return total, compatible


assert flags(4, 7) == (3650, 0)
assert flags(2, 7) == (8, 8)  # The excluded standard representation.
print("All 3650 proper nonzero subspaces fail in dimension 4 over F_7.")
print("All 8 lines pass in dimension 2 over F_7.")

samples = 0
for n, p in [(4, 7), (6, 11), (6, 13), (8, 11), (10, 13), (12, 17)]:
    h, x, y = generators(n)
    projector(n, p)
    assert len(set(h.diagonal() % p)) == n
    for a, b, c in product(range(p), repeat=3):
        z = (a * h + b * x + c * y) % p
        square = (z @ z) % p
        assert square[0, 2] == 2 * b * b % p
        assert square[n - 1, n - 3] == 2 * c * c % p
        assert bool(np.any(square)) == bool(a or b or c)
        samples += 1
print(f"No nonzero square-zero element among {samples} triples in six models.")

# At (g,e,p)=(3,4,13) the determinant alone permits both extreme blocks.
p, g, e = 13, 3, 4
chi = pow(2, e, p)
assert p > 2 * g + 1 and p - 1 > 2 * e and chi != 1
for scalar in (1, chi):
    assert pow(scalar, 2 * g, p) == pow(chi, g, p)
    assert pow(scalar, 2, p) != chi
assert int((generators(4)[0] ** 2).trace()) % 5 == 0
print("The pairing excludes both extreme blocks at (g,e,p)=(3,4,13).")
