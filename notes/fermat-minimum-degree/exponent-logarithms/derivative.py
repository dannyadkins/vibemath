"""Tests for differentiation in the parameter of a cyclic Fermat quotient."""

from ninth import inputs, reg, inv
from math import factorial
from flint import nmod_mat as M, nmod_poly as N
from primitive import series, projected, scalar
from certificate import wild, orbit_blocks
from irregular_four import exceptional, setup


def frob(p, m, q, scale):
    t = (q - 1) // p
    z = next(pow(j, t, q) for j in range(2, q) if pow(j, t, q) != 1)
    logs = {pow(z, j, q): j for j in range(p)}

    def dig(v):
        return logs[pow(v, t, q)]

    chars = M(
        [[pow(a, i, p) - 1 for i in range(2, p - 1, 2)] for a in range(2, p // 2 + 1)],
        p,
    )
    v = chars.inv() * M(
        [
            [
                dig(
                    (2 - pow(z, i, q) - pow(z, -i, q))
                    * pow(2 - z - pow(z, -1, q), -1, q)
                )
            ]
            for i in range(2, p // 2 + 1)
        ],
        p,
    )
    # The diagonal entries here were computed directly from real unit logs.
    for i in range(3, p - 1, 2):
        assert scale[p - i] == 2 * factorial(i - 1) * i * scalar(p, i) % p
    tested = 0
    for r in (1, 2, 3, 4, 5, 7):
        L = [(dig(i) + r * dig(1 - i)) % p for i in range(2, q)]
        A = N(
            [
                -sum(pow(a, j, p) for a in L) * pow(factorial(j), -1, p) % p
                for j in range(m + 1)
            ],
            p,
        )
        assert A[0] == 1
        H = A.derivative().mul_low(A.inverse_series_trunc(m), m).integral()
        for j in range(1, m + 1):
            if j % 2 == 0 or j == 1:
                assert not H[j]
                continue
            a = int(v[(p - j) // 2 - 1, 0])
            assert (
                int(H[j]) * scale[p - j] % p
                == -a * scalar(p, j) * (1 + r**j - (1 + r) ** j) % p
            )
            tested += bool(a and (1 + r**j - (1 + r) ** j) % p)
    return tested


def constants(p, n, syms, extra):
    P = p - 1
    m = P + 2 - n
    j = m // 2
    t = p // 2 + j
    cols = [
        (a, b) for a in range(2, P, 2) for b in range(a + 2, P, 2) if (a + b) % P == m
    ]
    rows = []
    for h, data in enumerate(([(L, T) for X, Y, L, T in syms], extra)):
        for L, T in data:
            row = [(L[a // 2] * T[b // 2] - T[a // 2] * L[b // 2]) % p for a, b in cols]
            v = reg(p, n - 4, L, T, False)[1]
            v += h * T[t] * (inv(t, p) - inv(j, p))
            rows.append(row + [h * T[j] % p, v % p])
    W = M(rows, p)
    A, d = W.rref()
    assert d == M([r[:-1] for r in rows], p).rank(), (p, n, d, len(cols))
    c = {}
    for i in range(3, n - 2, 2):
        a = i - 1
        b = n - i - 1
        if a == b:
            c[i] = inv(2, p)
        elif a > b:
            c[i] = (1 - c[n - i]) % p
        else:
            k = cols.index((P - b, P - a))
            pos = [
                r
                for r in range(d)
                if A[r, k] and all(A[r, h] == int(h == k) for h in range(len(cols) + 1))
            ]
            assert len(pos) == 1, (p, n, i)
            c[i] = (m * inv(2, p) - (P - a) - m * int(A[pos[0], len(cols) + 1])) % p
    return c


def check(p, m):
    assert not exceptional(p) and m <= p // 2 - 3
    assert sum(wild(p, r) for r in range(1, p - 1)) >= m - 1
    x = N([0, 1], p)
    rows, d = series(p, m)
    blocks = orbit_blocks(p)
    hs = [x * x - x + 1] + [h for h, mult in blocks]
    Rs = [projected(p, h, rows, d) for h in hs]
    scale, syms, q, factor = setup(p, [])
    print("Frobenius", p, q, m, frob(p, m, q, scale), flush=True)

    extra = inputs(p, extra=True)
    constraints = []
    mult = [v for h, v in blocks]
    for n in range(8, m + 1, 2):
        coef = constants(p, n, syms, extra)

        def row(R):
            return (
                int(R[n][1])
                + sum(
                    j * scalar(p, j) * coef[j] * int(R[n - j][0])
                    for j in range(3, n - 2, 2)
                )
            ) % p

        assert row(Rs[0]) == 0
        w = [row(R) for R in Rs[1:]]
        assert sum(v * a for v, a in zip(mult, w)) % p == 0
        constraints.append(w)
    A = M(constraints, p)
    rank = A.rank()
    print("rank", p, m, rank, len(mult), "rows", len(constraints), flush=True)
    assert rank == len(mult) - 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (47, 61, 71, 83, 97, 107, 127, 193, 331):
        check(p, min(p // 2 - 3, 48))
