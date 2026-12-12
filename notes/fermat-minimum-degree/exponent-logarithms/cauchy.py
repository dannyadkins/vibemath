"""Fermat multiplicities from Cauchy numerators and two calibrated moment rows."""

from math import comb
from flint import fmpz, nmod_poly as N, nmod_mat as M


def series(p):
    F = [1]
    for j in range(1, p):
        F.append(F[-1] * j % p)
    inv = [0] + [F[k - 1] * pow(F[k], -1, p) % p for k in range(1, p)]
    I = [pow(x, -1, p) for x in F]
    h = N(I[1:], p).inverse_series_trunc(p - 1)
    B = [int(h[j]) * F[j] % p for j in range(p - 1)]
    g = p // 2
    d = (g - 1) // 3
    T = N(
        [
            (F[g - i - 1] * I[2 * i] * I[g - 3 * i - 1] * inv[2 * i + 1]) % p
            for i in range(d, -1, -1)
        ],
        p,
    )
    return T, inv, B


def symbol_rows(p, inv, B):
    P = p - 1
    if min(B[p - 3], B[p - 5], B[p - 7]) == 0 or p <= 41:
        return [], []
    J = range(3, P, 2)
    beta = {j: B[p - j] * inv[p - j] % p for j in J}
    pair = {
        j: -beta[j] * (pow(2, p - j, p) - 1) * (pow(3, p - j, p) - 1) % p for j in J
    }
    out = []
    constants = []
    for n in (8, 10):
        R = []
        D = []
        for j in J:
            r = (j + 1 - n) % P
            b = (
                0
                if j < n - 1
                else sum(inv[1 : j + 1])
                if r == 0
                else (comb(j, n - 1) - 1) * inv[r]
            )
            c = B[r] * (1 - (n - 1) * b)
            v = 0
            if j < n - 1:
                y = n * beta[n - j]
                if j == 3:
                    c += y
                    v = -y
                elif n - j == 3:
                    v = y
                else:
                    assert 2 * j == n
                    c += y * inv[2]
            R.append(c % p)
            D.append(v % p)

        def inner(V, w):
            return sum(r * w[j] for r, j in zip(V, J)) % p

        assert inner(R, beta) == inner(D, beta) == 0
        a = -inner(R, pair) * pow(inner(D, pair), -1, p) % p
        c = [(r + a * v) % p for r, v in zip(R, D)]
        assert inner(c, pair) == 0
        out.append(c)
        constants.append(a)
    return out, constants


def functional(p, inv, row):
    # Transform a linear form on A_j to a linear form on U_{k-1}.
    g = p // 2
    factors = [int(a) for a, b in fmpz(p - 1).factor()]
    u = next(
        a for a in range(2, p) if all(pow(a, (p - 1) // q, p) != 1 for q in factors)
    )
    F = [0] + [-z * inv[j] % p for z, j in zip(row, range(3, p - 1, 2), strict=True)]
    b = [1]
    h = 1
    for k in range(1, 2 * g):
        h = h * u * u % p
        b.append(b[-1] * h % p)
    V = N([x * y % p for x, y in zip(F, b)], p).reverse(degree=g - 1)
    W = V * N([inv[k] for k in b], p)
    out = [0] * (p - 1)
    a = 1
    for r in range(g):
        val = b[r] * int(W[g - 1 + r]) % p
        out[a - 1] = out[p - a - 1] = val
        a = a * u % p
    return out


def numerators(p, d):
    z = N([0, 1], p)
    v = z - z * z
    Q = 1 - v
    delta = (2 * z - 1) * (z + 1) * (z - 2)
    base = -delta * Q ** (p // 2 - 2 - 3 * d)
    u = base * v ** (2 * d)
    for i in range(d):
        yield u
        u = u // (v * v) * (Q**3)


def cartier(p, T):
    d = T.degree()
    z = N([0, 1], p)
    D = z * T
    f = z.pow_mod(p, D)
    t = 1 + 0 * z
    W = T.reverse().inverse_series_trunc(d)
    for i in range(1, d + 1):
        t = t * f % D
        v = t - z**i
        yield (v.reverse(degree=d) * W).truncate(d).reverse(degree=d - 1)


def matrix(p, T, inv, B):
    d = T.degree()
    U = list(numerators(p, d))
    rows, C = symbol_rows(p, inv, B)
    A = M([[int(f[i]) for i in range(p - 1)] for f in U], p)
    if rows:
        R = M([functional(p, inv, r) for r in rows], p) * A.transpose()
        R = R.tolist()
    else:
        R = []
    F = M([[int(r[i]) for i in reversed(range(d))] for r in cartier(p, T)], p)
    return F, R, C


def test(p):
    from moments import table

    T, inv, B = series(p)
    d = T.degree()
    X = N([0, 1], p)
    S, A = table(p)
    assert S == T
    F, R, C = matrix(p, T, inv, B)
    # Compute the residue pairing by expansion at infinity.
    W = T.reverse().inverse_series_trunc(d)
    U = list(numerators(p, d))
    for j in range(3, p - 1, 2):
        f = A[j] % (X * T)
        vals = (f.reverse(degree=d) * W).truncate(d)
        row = functional(p, inv, [int(i == j) for i in range(3, p - 1, 2)])
        assert all(row[i - 1] == -inv[j] * pow(i, 1 - j, p) % p for i in range(1, p))
        for i, u in enumerate(U):
            v = sum(int(u[k]) * row[k] for k in range(p - 1)) % p
            assert v == int(vals[i]), (p, j, i, v, vals[i])
    _, factors = T.factor()
    assert F.rank() == d - len(factors), (p, d, F.rank(), len(factors))
    P = X * T.derivative() - T * d
    V = M([[int(P[k])] for k in range(d)], p)
    assert V.rank() == 1 and (F * V).rank() == 0
    if R:
        assert (M(R, p) * V).rank() == 0
    return p, d, len(factors), C


if __name__ == "__main__":
    for p in range(11, 200, 2):
        if fmpz(p).is_prime():
            print(test(p), flush=True)


def pullback(f, p):
    """Return v^(2 deg f) f(Q^3/v^2) by homogeneous Horner evaluation."""
    z = N([0, 1], p)
    v = z * (1 - z)
    a, b = (1 - v) ** 3, v * v

    def rec(i, length):
        if length == 1:
            return 0 * z + f[i]
        n = length // 2
        return rec(i, n) * b ** (length - n) + rec(i + n, length - n) * a**n

    return rec(0, f.degree() + 1)


def blocks(p, T, inv, B):
    """Columns for multiplicity one on a whole arithmetic permutation orbit."""
    rows, C = symbol_rows(p, inv, B)
    E = [N(functional(p, inv, r)[::-1], p) for r in rows]
    z = N([0, 1], p)
    v = z * (1 - z)
    Q = 1 - v
    L = N(inv, p)
    qpart = (L // Q) * Q.derivative()
    scale, g = T.factor()
    assert scale == 1
    prod = 0 * z + 1
    V = []
    for f, m in g:
        prod *= f**m
        d = f.degree()
        e = 2 if d == 1 and int(f(27 * inv[4] % p)) == 0 else 1
        H = pullback(f, p)
        A, r = divmod(L, H)
        assert not r
        U = (A * H.derivative() - 3 * d * qpart) * inv[e]
        assert U.degree() < p - 1
        vals = [int((U * r)[p - 2]) for r in E]
        assert m * e in [1, 2]
        V.append((6 * d // e, m * e, *vals))
    assert prod == T
    V.sort()
    assert sum(d * m for d, m, *_ in V) == 6 * T.degree()
    for i in range(len(rows)):
        assert sum(m * r[i] for _, m, *r in V) % p == 0
    return V, C
