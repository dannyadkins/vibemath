"""Fermat moment equations in the global cyclotomic basis, including irregular indices."""

from math import comb, factorial

from flint import fmpz
from flint import nmod_mat as M
from flint import nmod_poly as N

from irregular_four import exceptional, setup
from moments import bern, entry, table
from ninth import inputs, inv, reg


def families(p, depths):
    scale, syms, q, _ = setup(p, depths)
    for X, Y, L, T in syms:
        X[0] = Y[0] = 0
    half = inv(2, p)
    for a, (L, T) in enumerate(inputs(p, extra=True), 2):
        X = {0: 1}
        Y = {0: 0}
        for i in scale:
            h = pow(3, i, p) - 1
            X[i] = (pow(a + 1, i, p) + pow(a - 1, i, p) - h) * half % p
            Y[i] = (pow(a, i, p) - 1) * h * half % p
            assert L[i // 2] == X[i] * scale[i] % p
            assert T[i // 2] == Y[i] * scale[i] % p
        syms.append((X, Y, L, T))
    return syms, q


def equations(p, n, syms, cup, extra=(), direct=()):
    P = p - 1
    m = P + 2 - n
    cols = [(a, (m - a) % P) for a in range(0, P, 2) if a < (m - a) % P]
    rows = []
    for X, Y, L, T, *add in syms + list(extra):
        W = [(X[a] * Y[b] - X[b] * Y[a]) % p for a, b in cols]
        if not cup:
            j = m // 2
            t = p // 2 + j
            R = reg(p, n - 4, L, T, False)[1] + X[0] * T[t] * (inv(t, p) - inv(j, p))
            W.append((R + sum(add)) % p)
        rows.append(W)
    rows.extend(direct)
    B = M(rows, p)
    if cup:
        Z, k = B.nullspace()
        if k != 1:
            return None, k
        v = [int(Z[i, 0]) for i in range(len(cols))]
    else:
        A, k = B.rref()
        assert k == M([row[:-1] for row in rows], p).rank(), (p, n, k, len(cols))
        v = [None] * len(cols)
        for i in range(k):
            j = next(h for h in range(len(cols)) if A[i, h])
            if all(not A[i, h] for h in range(j + 1, len(cols))):
                v[j] = int(A[i, len(cols)])

    def value(r, s):
        if r == s:
            return 0
        x = v[cols.index((min(r, s), max(r, s)))]
        if x is None:
            raise KeyError
        return x if r < s else -x

    out = []
    for j in range(3, P, 2):
        s = p - j
        beta = bern(p, s) * inv(s, p) % p
        w = 0 if cup else beta * entry(p, n, j)
        if j < n - 1:
            r = m + P - s
            try:
                t = value(r, s)
            except KeyError:
                return None, len(cols) - k
            K = -comb(s, P - r)
            extra = K * t * inv(4, p)
            if cup:
                w = extra
            else:
                w += (
                    n * beta * bern(p, r) * inv(r, p) * (m * inv(2, p) - r)
                    + m * factorial(m) * n * extra
                )
        out.append(w % p)
    assert sum(out) % p == 0, (p, n, cup, "line")
    assert (
        sum(
            w * (pow(2, p - j, p) - 1) * (pow(3, p - j, p) - 1)
            for j, w in zip(range(3, P, 2), out)
        )
        % p
        == 0
    ), (p, n, cup, "pair")
    return out, 0


def check(p, complete=False):
    P = p - 1
    depths = exceptional(p)
    missing = [P - k for k in depths]
    assert complete or missing
    syms, q = families(p, depths)
    T, A = table(p)
    S = T // T.gcd(T.derivative())
    size = S.degree()
    rows = []
    omitted = []
    for n in range(6, P, 2):
        extra = []
        if complete and 2 * n == p + 1:
            from quadratic import CASES, supplements

            if p in CASES:
                extra = list(supplements(p, CASES[p]))
        row, k = equations(p, n, syms, n in missing, extra)
        if row is None:
            omitted.append((n, k))
        else:
            rows.append(row)
    U = M(rows, p)
    # Unknowns are the weights of the geometric orbits and an extra
    # unit coordinate for each invisible Bernoulli coefficient.
    B = []
    E = []
    for j in range(3, P, 2):
        s = p - j
        u = A[j] % S
        L = [int(u[i]) for i in range(size)]
        if s in missing:
            B.append([0] * size + [int(s == b) for b in missing])
            E.append(L + [0] * len(missing))
        else:
            B.append([a * s * inv(bern(p, s), p) % p for a in L] + [0] * len(missing))
    Z = M((U * M(B, p)).tolist() + E, p)
    _, d = Z.nullspace()
    assert d == 1 and U.rank() == len(rows)
    h = T.degree()
    t = N([0, 1], p)
    tr = h - t * T.reverse().derivative() * T.reverse().inverse_series_trunc(size)
    b = p // 2 - 1 - 3 * h
    line = [int(tr[i]) for i in range(size)] + [
        (1 + b * (pow(2, s, p) - 1) * (pow(3, s, p) - 1)) % p for s in missing
    ]
    v = M([[a] for a in line], p)
    assert v.rank() == 1 and (Z * v).rank() == 0
    assert M(B, p) * v == M(
        [
            [(1 + b * (pow(2, s, p) - 1) * (pow(3, s, p) - 1)) % p]
            for s in range(P - 2, 0, -2)
        ],
        p,
    )
    assert omitted == ([(142, 1)] if p == 283 and not complete else [])
    return p, missing, q, len(rows), U.rank(), size, d, omitted


def small_roots():
    large = {}
    for p in range(11, 131):
        if not fmpz(p).is_prime():
            continue
        ell = N([0] + [pow(i, -1, p) for i in range(1, p)], p)
        n = sum(ell(x) == 0 for x in range(2, p))
        assert 2 * n < p - 5
        if n > 2:
            large[p] = n
    assert large == {59: 12, 79: 8, 83: 6}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    small_roots()
    totals = [0, 0, 0]
    for p in range(37, 300, 2):
        if fmpz(p).is_prime() and exceptional(p):
            data = check(p)
            print(*data, flush=True)
            totals[0] += 1
            totals[1] += data[3]
            totals[2] += len(data[1])
    print("primes rows cups", *totals)
    assert totals == [14, 1152, 15]
