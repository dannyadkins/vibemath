"""Check the bivariate forms, three cusp arguments, and permutation signs."""

from math import comb, factorial
from random import Random

from flint import nmod_poly as N

from obstruction import graph


def verify(p):
    rng = Random(p)
    w = N([0, 1], p)
    f = w**2 - w + 1
    y = 1 - w
    delta = w - y
    h = (p - 3) // 2
    fac = [factorial(i) % p for i in range(p)]
    inv = [pow(x, -1, p) for x in fac]
    G = graph(p, p - 1)
    gpow = [1 + w * 0]
    for _ in range(p // 2):
        gpow.append(G.mul_low(gpow[-1], p))
    A = [0] * 4 + [rng.randrange(p) for _ in range(4, h)]
    B = [0] * 4 + [rng.randrange(p) for _ in range(4, h)]
    # A and B are the normalized coefficients. First build the binary form
    # by substitution, keeping bidegrees strictly below p in each variable.
    form = [[0] * p for _ in range(p)]
    for r in range(4, h):
        for i in range(p - r + 1):
            d = p - r - i
            if 2 * d >= p:
                continue
            for n in range(2 * d, p, 3):
                v = inv[i] * inv[d] * int(gpow[d][n]) % p
                form[n][i] += A[r] * v
                form[i][n] += B[r] * v * (-1) ** (i + n)

    deriv = [w]
    for _ in range(h):
        deriv.append(w * (1 - w) * deriv[-1].derivative())
    phi = []
    for e in range(h + 1):
        pol = N(
            [fac[e + k] * inv[k] * int(gpow[k][e + k]) % p for k in range(e + 1)],
            p,
        )
        phi.append(pol)
        if e > 0:
            assert (deriv[e] - delta * (-delta) ** e * int(pol(1))) % f == 0

    count = 0
    for j in (-1, 0, 1, 2, 3, 4):
        row = [0] * (p + 1)
        for r in range(4, h):
            for k, v in enumerate(phi[r - j].coeffs()):
                row[r + k] += A[r] * int(v)
                row[p + j - r - k] += B[r] * int(v) * (-1) ** (1 + j)
        for i in range(p + 1):
            n, m = i - j, p - i
            z = form[n][m] * fac[n] * fac[m] if 0 <= n < p and 0 <= m < p else 0
            assert (row[i] - z) % p == 0
            count += 1
        for xi in (1 + 0 * w, -w, -y):
            left = sum(row[i] * xi ** (i % 3) for i in range(p + 1))
            right = sum(
                (
                    A[r] * xi ** ((2 * r - j) % 3)
                    + B[r] * (-1) ** (j + 1) * xi ** ((-1 - 2 * r - j) % 3)
                )
                * int(phi[r - j](1))
                for r in range(4, h)
            )
            assert (left - right) % f == 0

    # Force both charts to agree with the raw binomial weights at each sample.
    for u in range(2, p):
        Z = (u - y) * (u - w).pow_mod(p * p - 2, f) % f
        values = []
        for a in range(1, p):
            q = a * pow(u, -1, p) % p
            if a < q:
                b, c = q - a, p - q
                X = w.pow_mod(a, f) * y.pow_mod(b, f) % f
                Y = w.pow_mod(b, f) * y.pow_mod(a, f) % f
                assert (
                    (-1) ** (a + c) * w.pow_mod(b, f) * y.pow_mod(c, f) + w * X
                ) % f == 0
                assert ((b + y * a) + w * (a + y * c)) % f == 0
                values.append((q, comb(q, a) % p, X, Y))
        for e in range(h + 1):
            for i, t in ((2, Z), (3, Z.pow_mod(p, f))):
                actual = sum(pow(q[0], e, p) * q[1] * q[i] for q in values) % f
                predicted = (t - 1) * (1 - t).pow_mod(e, f) * phi[e].compose_mod(t, f)
                assert (actual - predicted) % f == 0
    return count, 2 * (p - 2) * (h + 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checks = [verify(p) for p in (11, 17, 23, 29, 41, 53, 83, 101, 113)]
    print("binary coefficients, raw evaluations", *map(sum, zip(*checks)))
