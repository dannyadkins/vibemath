"""Cycle signs and low-index weights of the binomial columns."""

from math import comb, factorial
from flint import nmod_poly as N


def test(p):
    g = p // 2
    w = N([0, 1], p)
    y = 1 - w
    f = w * w - w + 1
    assert w.pow_mod(p, f) == y
    H = (p - 7) // 2
    n = 0
    for a in range(1, p - 1):
        for b in range(1, p - a):
            c = p - a - b
            assert (
                comb(a + b, a) * factorial(a) * factorial(b) * factorial(c)
                - (-1) ** c * c
            ) % p == 0
            z = w.pow_mod(a, f) * y.pow_mod(b, f) % f
            assert (-1) ** (c + a) * w.pow_mod(b, f) * y.pow_mod(c, f) % f == -w * z % f
            assert (b + y * a) % f == (-w * (a + y * c)) % f
    # Test the rotation of every normalized column through index g-3.
    # The column at i is Z^i times a function of the single index e=i-l.
    K = {}
    for u in range(2, p):
        Z = (u - y) * (u - w).pow_mod(p * p - 2, f) % f
        D = {}
        for a in range(1, p):
            q = a * pow(u, -1, p) % p
            if q > a:
                D[q] = comb(q, a) % p * w.pow_mod(a, f) * y.pow_mod(q - a, f) % f
        data = {}
        for e in range(3 - g, H):
            t = sum(pow(q, e, p) * v for q, v in D.items()) % f
            v = -(1 - Z).pow_mod((-e - 1) % (p * p - 1), f) * t % f
            data[e] = v
        K[u] = (Z, data)
    for u, (Z, data) in K.items():
        V, T = K[(u - 1) * pow(u, -1, p) % p]
        assert V == -y * Z % f
        for e, d in data.items():
            assert T[e] == (-y).pow_mod(e % 3, f) * d % f, (p, u, e)
            n += 1
    print("cycle", p, n)
    return n


if __name__ == "__main__":
    assert __debug__
    print("total", sum(test(p) for p in (11, 17, 23, 29, 41, 53, 83, 101, 113)))
