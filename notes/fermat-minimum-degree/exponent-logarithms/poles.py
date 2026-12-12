"""Compare (20)–(24) with direct interpolation over the prime field."""

from math import comb, factorial, prod
from flint import nmod_poly


def check(p):
    X = nmod_poly([0, 1], p)
    B = X * X - X + 1
    ell = nmod_poly([0] + [pow(j, -1, p) for j in range(1, p)], p)
    assert not ell % B
    fac = [factorial(j) % p for j in range(p)]

    def inv(j):
        return pow(j, -1, p)

    def choose(x, n):
        return prod((x - j) % p for j in range(n)) * inv(fac[n]) % p

    for r in range(1, p - 1):
        u = inv(1 + r)
        I = [a for a in range(1, p) if a + r * a % p < p]
        g = (p - 1) // 2
        assert len(I) == g
        direct = {i: [0] * p for i in "XYZ"}
        ts = []
        for a in I:
            b = r * a % p
            q = a + b
            c = p - q
            weight = inv(prod(1 - a * inv(j) for j in I if j != a))
            assert (
                weight
                == pow(a, a, p)
                * pow(b, b, p)
                * pow(c, c, p)
                * inv(fac[a] * fac[b] * fac[c])
                % p
            )
            C = pow(u, a, p) * pow(1 - u, b, p) % p
            assert (weight + comb(q, a) * C) % p == 0
            direct["X"][a] = comb(q, a) % p
            direct["Y"][b] = (-1) ** (p - b) * comb(q, a) % p
            direct["Z"][c] = (-1) ** (p - a) * comb(q, a) % p
            ts.append((a, b, q, X**a * (1 - X) ** b * (comb(q, a) % p)))
        for j in range(1, p):
            assert direct["X"][j] == choose(j * inv(u), j)
            assert direct["Y"][j] == (-1) ** (p - j) * choose(j * inv(1 - u), j) % p
            assert direct["Z"][j] == -choose(j - 1 - j * u, j - 1) % p
        F = ell
        for e in range(-1, g):
            assert sum(poly * pow(q, e, p) for a, b, q, poly in ts) == F
            if e == 0:
                assert F == (u - X) ** (p - 1) - 1
            if e >= 1 and B(u):
                assert F % B == ((u - X**p) * H * powmod(u - X, -(2 * e + 1), B, p)) % B
            if e == 0:
                H = X * (1 - X)
            if e >= 1:
                H = X * (1 - X) * ((u - X) * H.derivative() + (2 * e + 1) * H)
            F, rem = divmod(F.derivative() * X * (1 - X), u - X)
            assert not rem
        y = 1 - X
        alpha = -(X**p) * powmod(y, -p, B, p) % B
        for a, b, q, poly in ts:
            assert not ((a + alpha * b) * (y**p) - q * (u - X**p)) % B
    print("checked", p, p - 2, "parameters")


def powmod(f, n, B, p):
    # Both quadratic algebras are products of fields of degree dividing two.
    return (f % B).pow_mod(n % (p * p - 1), B)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 59, 83, 97):
        check(p)
