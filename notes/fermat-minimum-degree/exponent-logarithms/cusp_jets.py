"""Cusp row normalizations and the number of unramified centers."""

from math import comb
from flint import fmpz, nmod_mat


def count(p):
    # ell(x) = (1 - x^p - (1-x)^p)/p.
    n = sum(
        (pow(x, p, p * p) + pow(1 - x, p, p * p) - 1) % (p * p) == 0
        for x in range(2, p)
    )
    k = p - 3 - n
    d = (p + 4) // 3
    assert k >= 2 * d - 1 and 2 * d < p
    return n


def rows(p):
    d = (p + 4) // 3
    assert 2 * d - 3 <= p - 4
    V = [[pow(a, -2 * r, p) for r in range(d)] for a in range(1, d + 1)]
    assert nmod_mat(V, p).rank() == d
    tested = 0
    for U in range(2, p):
        u = pow(U, -1, p)
        for a in range(1, d + 1):
            q = a * U % p
            for r in range(d):
                j = 2 * r - 1
                W = pow(q, -j, p) * comb(q, a) % p if q > a else 0
                left = W * pow(U, j - 1, p) % p
                right = V[a - 1][r] * a * comb(a * U, a) * u % p
                assert left == right
                tested += 1
        # Check every monomial permitted in a multiplier after changing chart.
        S, J = 1 - u + u * u, u * (1 - u)
        for i in range(d):
            for b in range(1, (2 * d - 3 - 2 * i) // 3 + 1, 2):
                t = 2 * i + 3 * b
                assert (
                    pow(U, t, p) * pow(S, i, p) * pow(J, b, p)
                    - pow(U * U - U + 1, i, p) * pow(U * (U - 1), b, p)
                ) % p == 0
                tested += 1
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small = [p for p in range(17, 442) if fmpz(p).is_prime()]
    counts = [count(p) for p in small]
    print(len(small), "primes,", max(counts), "maximum double roots")
    print(sum(rows(p) for p in small if p <= 79), "column and multiplier tests")
