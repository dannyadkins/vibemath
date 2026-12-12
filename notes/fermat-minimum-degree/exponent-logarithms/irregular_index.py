"""A single missing odd character and the three coordinate transpositions."""

from fractions import Fraction as Q
from math import comb, factorial, gcd
from flint import fmpq_poly as R, fmpz, nmod_poly as N


def upper(j, k):
    # [z^(p-2-k)] G_j
    if k < j:
        return Q(0)
    a = [1] + [0] * k
    for i in range(1, k + 1):
        a = [1] + [a[l] + i * a[l - 1] for l in range(1, k + 1)]
    return Q(a[k - j], factorial(k))


def difference(j, k):
    n = k + 1
    H = sum(Q(1, i) for i in range(1, k + 1))
    q = sum((-1) ** (i - 1) * comb(n, i) * Q(1, i**j) for i in range(1, n + 1)) - Q(
        1, n**j
    )
    return q - (2 - 2 * Q(1, 2**j)) * H


def small():
    for j in range(3, 22, 2):
        g = 0
        for k in (3, 5, 7):
            if k == j:
                continue
            b = difference(j, k)
            if k >= j:
                b -= upper(j, k) * difference(j, j) / upper(j, j)
            for ell, _ in fmpz(b.denominator).factor():
                assert ell < 37
            g = gcd(g, b.numerator)
        assert g and all(ell < 37 for ell, _ in fmpz(g).factor())
        print("small", j, g)


def products():
    x = R([0, 1])
    f = {1: x**0, 2: x}
    H = Q(1)
    expected = {
        10: R([-241, -175, 390]),
        16: R([-29652681, -21923048, 48358380, 2520]),
        22: R([-138213998407615, -104122497826853, 227249218802760, 24446170980]),
    }
    for n in range(3, 23):
        H += Q(1, n - 1)
        d = next((a for a in range(2, n) if n % a == 0), None)
        if d:
            f[n] = f[d] * f[n // d]
        if n % 2:
            continue
        rhs = (2 - 2 * x) * H.numerator / H.denominator
        v = sum(
            (-1) ** (i - 1) * comb(n, i) * f[i] for i in range(1, n + 1) if i != n - 1
        )
        y = (rhs + f[n] - v) / n
        if n - 1 in f:
            a = f[n - 1] - y
            assert a.denom() == {10: 3600, 16: 60480, 22: 7318080}[n]
            assert a * a.denom() == (x - 1) * (2 * x - 1) * expected[n]
            print("product", n - 1, a.denom())
        else:
            f[n - 1] = y


def check(p):
    z = N([0, 1], p)
    d = p - 2
    L = N([0] + [pow(i, -1, p) for i in range(1, p)], p)
    K = [None, z]
    while len(K) <= d:
        K.append((z - z * z) * K[-1].derivative())
    B = L // (z - z * z)
    assert B == K[d].derivative()
    count = 0
    for j in range(3, p - 1, 2):
        G = K[p - j - 1].derivative()
        assert G.degree() == d - j and G(1 - z) == G
        v = [0] + [pow(i, -j, p) for i in range(1, p)]
        for k in range(d + 1):
            assert (
                G[k]
                == sum((-1) ** (i - 1) * comb(k + 1, i) * v[i] for i in range(1, k + 2))
                % p
            )
            t = upper(j, k)
            assert G[d - k] == t.numerator * pow(t.denominator, -1, p) % p
        rev = G.reverse(degree=d)
        assert rev(1 - z) == N(v[1:], p)
        U = G - B
        assert U(0) == U(1) == 0
        # Cauchy transform at infinity, through the moment of index p-2.
        W = U.reverse(degree=d).mul_low(L.reverse().inverse_series_trunc(d + 1), d + 1)
        for i in range(3, p - 1, 2):
            actual = sum(int(K[i][k]) * int(W[k]) for k in range(i + 1)) % p
            assert actual == (-pow(j, -1, p) if i == j else 0) % p, (p, j, i, actual)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    small()
    products()
    print(
        "inverse tests",
        sum(check(p) for p in (11, 13, 17, 23, 37, 41, 59, 67, 83, 101)),
    )
