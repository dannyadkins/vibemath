"""Exact determinant and denominator tests on product tangent spaces and glued lattices."""

from fractions import Fraction as F
from math import prod
from random import Random

rng = Random(2907)


def det(a):
    m = [list(map(F, row)) for row in a]
    n = len(a)
    v = 1
    for i in range(n):
        k = next((k for k in range(i, n) if m[k][i]), None)
        if k is None:
            return 0
        if k != i:
            m[k], m[i] = m[i], m[k]
            v = -v
        x = m[i][i]
        v *= x
        for k in range(i + 1, n):
            y = m[k][i] / x
            for j in range(i, n):
                m[k][j] -= m[i][j] * y
    return v


def matrix(r, n=None):
    return [[rng.randint(-6, 6) for j in range(n or r)] for i in range(r)]


def full(r):
    while True:
        a = matrix(r)
        if det(a):
            return a


def times(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


tests = 0
for r in range(1, 4):
    for t in range(1, 5):
        for s in (1, 2, 4):
            for _ in range(6):
                B = full(t * r)
                k = prod(det(B) for _ in range(s))
                total = 1
                for a in range(s):
                    m = []
                    for i in range(t):
                        # One contraction with a Wronskian and r-1 cotangent arguments.
                        u = full(r)
                        k *= det(u)
                        m.extend(
                            [[0] * (i * r) + row + [0] * (r * (t - i - 1)) for row in u]
                        )
                    total *= det(times(m, B))
                assert total == k
                tests += 1
print(tests, "exact tests for a common determinant power in random frames")
glued = 0
for D in range(2, 26):
    for a in range(D):
        # A rank-two lattice with integral basis e1, e2+a/D e1.
        # e1 and e2 axes generate rationally complementary summands.
        B = [[1, F(a, D)], [0, 1]]
        inv = [[1, F(-a, D)], [0, 1]]
        P = times(times(inv, [[1, 0], [0, 0]]), B)
        c = F(a, D).denominator
        assert all((c * entry).denominator == 1 for row in P for entry in row)
        U = [[1, -a * c // D], [0, c]]
        assert det(U) == c
        assert times(B, U) == [[1, 0], [0, c]]
        glued += 1
print(
    glued,
    "glued lattice examples with the projector denominator equal to the summation index",
)
