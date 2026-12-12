"""Independent line jet checks over the prime field. Requires python-flint."""

from math import comb, factorial
from random import Random

from flint import fmpq, fmpz, nmod_mat as Matrix, nmod_poly as Poly


def chart(p):
    # Column k of B holds log(1+t)^k/(1+t) through degree p-2.
    log = Poly([0] + [(-1) ** (a - 1) * pow(a, -1, p) for a in range(1, p - 1)], p)
    f = Poly([(-1) ** i for i in range(p - 1)], p)
    columns = []
    for k in range(p - 1):
        columns.append([int(f[i]) for i in range(p - 1)])
        if k + 3 < p - 1:
            assert (48 * int(f[k + 3]) + (k + 3) * (k + 4) ** 2) % p == 0
            assert f[k + 3] != 0
        f = (f * log).truncate(p - 1)
    return Matrix(columns, p).transpose()


def verify(p):
    D = p - 3
    pairs = [(a, b) for a in range(1, p - 1) for b in range(1, p - a)]
    fac = [factorial(i) % p for i in range(p)]
    inv = [pow(v, -1, p) for v in fac]
    rng = Random(415 * p)
    F = Matrix(p - 1, p - 1, p)
    for a, b in pairs:
        c = p - a - b
        f = fac[D] * inv[a - 1] * inv[b - 1] * inv[c - 1] * (-1) ** c % p
        assert f == fac[D] * a * b * comb(a + b, a) % p
        F[a - 1, b - 1] = f * rng.randrange(p) % p
    A = Matrix(
        [[pow(a, i, p) * inv[i] % p for a in range(1, p)] for i in range(p - 1)], p
    )
    T = A * F * A.transpose()
    B = chart(p)
    R = B * T * B.transpose()
    C = Matrix([[comb(a, i) % p for a in range(p - 1)] for i in range(p - 1)], p)
    G = C * F * C.transpose()
    for i in range(p - 1):
        for j in range(p - 1 - i):
            assert R[i, j] == G[i, j]
            if i + j == p - 2:
                assert G[i, j] == 0

    # Reconstruct each homogeneous piece by grouping by u before summing.
    z = {
        (a, b): int(F[a - 1, b - 1]) * pow(fac[D] * a * b * comb(a + b, a), -1, p) % p
        for a, b in pairs
    }
    for t in range(D + 2):
        W = [0] * p
        for a, b in pairs:
            u = a * pow(a + b, -1, p) % p
            W[u] += z[a, b] * comb(a + b, a) * pow(a + b, t - D, p)
        for i in range(t + 1):
            v = sum(
                pow(u, i + 1, p) * pow(1 - u, t + 1 - i, p) * W[u] for u in range(2, p)
            )
            assert int(T[i, t - i]) == fac[D] * inv[i] * inv[t - i] * v % p

    # Compute the small cases on all original z coordinates.
    if p <= 43:

        def row(j, u):
            return [
                comb(a + b, a) * pow(a + b, -j, p) % p
                if (u * (a + b) - a) % p == 0
                else 0
                for a, b in pairs
            ]

        rows = [row(j, u) for j in (-1, 0, 1, 3) for u in range(2, p)]
        for t in range(D - 4):
            for k in range(t + 1):
                rows.append(
                    [
                        a * b * comb(a + b, a) * pow(a, k, p) * pow(b, t - k, p) % p
                        for a, b in pairs
                    ]
                )
        beta = fmpq.bernoulli(p - 3) / 6
        c = int(beta.p) * pow(int(beta.q), -1, p) % p
        for u in range(2, p):
            rows.append(
                [
                    (v + c * u * (1 - u) * w) % p
                    for v, w in zip(row(5, u), row(2, u), strict=True)
                ]
            )
        rank = Matrix(rows, p).rank()
        # At the irregular prime 37 this particular test has nullity one.
        assert rank == len(pairs) - (p == 37)
        print("five rows", p, rank, len(pairs))

    if p >= 41:
        # Restrict to the kernel of J on the first layer and JS on the second,
        # represented by powers over the ground field or their two conjugate
        # components, computed by reducing the slope modulo t^2+t+1.
        cols = []
        for j in (2, 4):
            t = D - j
            for h in range(3 if j == 2 else 5):
                R = Matrix(p - 1, p - 1, p)
                for a in range(t + 1):
                    c = [
                        int(a == 0),
                        int(a == t),
                        (-1) ** a,
                        (1, 0, -1)[a % 3],
                        (0, 1, -1)[a % 3],
                    ][h]
                    R[a, t - a] = comb(t, a) * c % p
                G = B * R * B.transpose()
                cols.append([int(G[a, D + 1 - a]) for a in range(D + 2)])
        assert Matrix(cols, p).rank() == 8
    return len(pairs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("coordinates", sum(verify(p) for p in range(11, 114) if fmpz(p).is_prime()))
