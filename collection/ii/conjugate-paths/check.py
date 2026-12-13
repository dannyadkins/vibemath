"""Exact small-prime and resultant checks for the five endpoints. Python 3."""

from fractions import Fraction
from itertools import product

# Descending coefficients
F = [1, 0, 0, 0, -2, -47]


def evaluate(a):
    return sum(c * a**i for i, c in enumerate(reversed(F)))


def remainder(coeffs, modulus, p):
    work = [a % p for a in coeffs]
    while len(work) >= len(modulus):
        a = work[0]
        for j, b in enumerate(modulus):
            work[j] = (work[j] - a * b) % p
        work.pop(0)
    return work


def determinant(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    n = len(a)
    value = 1
    for i in range(n):
        j = next(k for k in range(i, n) if a[k][i])
        if j != i:
            a[i], a[j] = a[j], a[i]
            value = -value
        value *= a[i][i]
        for k in range(i + 1, n):
            t = a[k][i] / a[i][i]
            for col in range(i, n):
                a[k][col] -= t * a[i][col]
    return value


def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


if not __debug__:
    raise RuntimeError("Run without -O so that all checks execute.")

for degree in (1, 2):
    for coeffs in product(range(7), repeat=degree):
        assert any(remainder(F, [1, *coeffs], 7))
print("No monic linear or quadratic divisor modulo 7.")

factor = [1, 9, 17]
assert all((a * a + 9 * a + 17) % 19 for a in range(19))
for root in (2, 3, 4):
    factor = convolution(factor, [1, -root])
assert [x % 19 for x in factor] == [x % 19 for x in F]
print("Degrees modulo 19 are 1, 1, 1, 2.")

# Sylvester determinant of the monic degree-five polynomial and its derivative.
derivative = [(5 - i) * c for i, c in enumerate(F[:-1])]
matrix = [[0] * i + F + [0] * (3 - i) for i in range(4)]
matrix += [[0] * i + derivative + [0] * (4 - i) for i in range(5)]
disc = determinant(matrix)  # (-1)^(5*4/2) = +1
assert disc == 3125 * 47**4 - 8192
print("Discriminant", disc)
for p, root in [(47, 0), (19, 2)]:
    assert disc % p and evaluate(root) % p == 0 and evaluate(root) % (p * p)
    assert all(evaluate(a) % p for a in (0, 1, 2) if a != root)
    digits = [a for a in range(p) if evaluate(root + p * a) % (p * p) == 0]
    assert len(digits) == 1 and digits[0] != 0
    print("At", p, "the simple root", root, "has nonzero next digit", digits[0])

assert Fraction(evaluate(0), 32 * evaluate(1)) == Fraction(47, 1536)
assert Fraction(evaluate(2), 32 * evaluate(1)) == Fraction(19, 1536)
print("Endpoint products verified.")
