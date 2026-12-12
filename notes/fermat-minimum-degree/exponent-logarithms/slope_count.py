"""Krylov determinant degree and finite pole checks for the slope count."""

from flint import nmod_poly as Z, nmod_mat as M
from math import comb
from random import Random
from cauchy import series
from weighted import factorials


def example(p, K, seed):
    rand = Random(seed)
    _, inv, B = series(p)
    F, I = factorials(p, inv)
    X = Z([0, 1], p)
    C = Z([1], p)
    A = []
    K2 = 2 * K
    for j in range(K2):
        A.append(C)
        C *= X + j + 1
    powers = [(X + j) ** ((j - 1) // 2 * (K - (j - 1) // 2)) for j in range(1, K2 + 1)]

    def prod(L):
        x = Z([1], p)
        for f in L:
            x *= f
        return x

    W = prod(powers)
    # M starts with the diagonal shifted to remove its first two poles.
    den = C // A[2] if K > 1 else Z([1], p)
    h = [[rand.randrange(p) if j < i else 0 for j in range(K)] for i in range(K)]

    def entry(i, j):
        k = 2 * (j - i)
        return (
            B[k]
            * inv[k]
            * (I[k] * prod([X + l for l in range(2 * i + 1, 2 * j + 1)]) - 1)
        )

    r = [entry(0, j) for j in range(1, K + 1)]
    mat = [
        [
            den * entry(i, j)
            if j > i
            else -h[i - 1][j - 1] * den
            if i > j
            else sum((den // (X + a) for a in range(3, 2 * i + 1)), X * 0)
            for j in range(1, K + 1)
        ]
        for i in range(1, K + 1)
    ]
    rows = [r]
    for i in range(1, K):
        rows.append(
            [
                sum((a * b for a, b in zip(rows[-1], col, strict=True)), X * 0)
                for col in zip(*mat, strict=True)
            ]
        )
    # Bareiss with exact polynomial division.
    divis = Z([1], p)
    for i in range(K - 1):
        assert rows[i][i]
        for j in range(i + 1, K):
            for l in range(i + 1, K):
                rows[j][l], rem = divmod(
                    rows[i][i] * rows[j][l] - rows[j][i] * rows[i][l], divis
                )
                assert not rem
        divis = rows[i][i]
    f, rem = divmod(rows[-1][-1] * W, den ** comb(K, 2))
    assert not rem
    assert f, (p, K, seed)
    lead = 1
    for j in range(1, K + 1):
        a = (j + 1) // 2
        t = j - a
        top = [
            [
                B[2 * (b - i)] * inv[2 * (b - i)] * I[2 * (b - i)] % p
                for b in range(K - a + 1, K + 1)
            ]
            for i in range(a)
        ]
        low = [[-h[i][b] for b in range(t)] for i in range(K - t, K)]
        lead = lead * (-1) ** (a * t) * int(M(top, p).det()) % p
        if t:
            lead = lead * int(M(low, p).det()) % p
    bound = K * (K + 1) * (2 * K + 1) // 3
    assert f.degree() <= bound and int(f[bound]) == lead, (p, K, seed)

    assert not f % (X**K)
    assert not f % (X + 2 * K + 1)
    count = 0
    for d in range(4 * K + 1, p - 2):
        x = d - 2 * K
        H = M([[int(t(x)) * inv[int(den(x))] % p for t in row] for row in mat], p)
        v = M([[int(t(x)) for t in r]], p)
        vals = []
        for i in range(K):
            vals.append(v.tolist()[0])
            v = v * H
        assert int(M(vals, p).det()) * int(W(x)) % p == int(f(x))
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    vals = [
        example(p, K, seed)
        for p in (101, 167, 257)
        for K in range(2, 11)
        for seed in range(3)
    ]
    print(len(vals), sum(vals))
