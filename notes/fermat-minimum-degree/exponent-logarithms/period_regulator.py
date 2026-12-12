"""A divided polynomial for the regulator. All computations use finite rings."""

from math import comb
from flint import nmod_poly as N, nmod_mat as M, fmpz
from cauchy import series
from hecke import matrices, indices, manin
from lifted_rank import coeffs
from weighted import factorials


def forms(q):
    if q == 1:
        # Twice the boundary at D_h/D_1.
        for s in [1, -1]:
            yield 1, 1, 0, 1, s
            yield -1, 0, 1, 1, s
        yield -2, 1, 0, 0, 1
    else:
        for a, b, c, e in matrices(q):
            yield 1, a, c, b, e
        yield -1, q, 0, 0, q
        yield -q, 1, 0, 0, 1


def polynomial(p, n, D, q):
    P = p - 1
    m = P + 2 - n
    j = m // 2
    mod = p * p
    poly = N([], mod)
    for v, a, c, b, e in forms(q):
        x = N([c, a], mod)
        y = N([e, b], mod)
        xx, yy = x * x, y * y
        B = N([D[0] * D[j] % p], mod)
        term = N([1], mod)
        for i in range(1, j + 1):
            term *= xx
            B = B * yy + term * (D[i] * D[j - i] % p)
        poly += v * B * (x**P - y**P)
    assert all(int(t) % p == 0 for t in poly), (p, n, q, poly)
    return N([int(t) // p for t in poly], p)


def divided(p, n, D, q):
    P = p - 1
    g = p // 2
    d = n - 2
    j = g - d // 2
    t = g + j
    H = polynomial(p, n, D, q)
    k = -g * pow(2 * j * t, -1, p) * (pow(2, -1, p) if q == 1 else 1)
    return [int(H[P - z]) * k % p for z in indices(d)]


def action(p, d, q):
    L = indices(d)
    A = [[0] * len(L) for z in L]
    for a, b, c, e in matrices(q):
        x = N([b, e], p)
        y = N([a, c], p)
        for l, i in enumerate(L):
            f = (x**i) * (y ** (d - i))
            for k, z in enumerate(L):
                A[k][l] += int(f[z]) - int(f[d - z])
    for l in range(len(L)):
        A[l][l] -= 1 + pow(q, d + 1, p)
    return A


def rows(p, n, D, q):
    d = n - 2
    a = manin(d) if q == 1 else action(p, d, q)
    b = divided(p, n, D, q)
    L = indices(d)
    return [
        [
            t * comb(d, i) * pow(comb(d, z) * pow(q, d, p), -1, p) % p
            for t, i in zip(r, L, strict=True)
        ]
        + [v]
        for r, z, v in zip(a, L, b, strict=True)
    ]


def solve(p, n, qs=(1, 2, 3, 5, 7), check=True):
    _, inv, B = series(p)
    P = p - 1
    g = p // 2
    d = n - 2
    m = P - d
    F, I = factorials(p, inv)
    D = [-2 * B[i] * I[i] % p for i in range(0, P, 2)]
    L = indices(d)
    assert B[n]
    W = []
    ranks = []
    for q in qs:
        W.extend(rows(p, n, D, q))
        A, r = M(W, p).rref()
        assert r == M([a[:-1] for a in W], p).rank(), (p, n, q, "inconsistent")
        ranks.append(len(L) - r)
        if not check and r == len(L):
            break
    assert r == len(L), (p, n, ranks)
    C = [0] * g
    for i, a in enumerate(L):
        r = P - a
        s = m + a
        u = int(A[i, len(L)])
        C[r // 2] = u
        C[s // 2] = -u % p
    v = C[:]
    for a in L:
        r = P - a
        s = m + a
        t = (s - r) * inv[2] * inv[m - 1] * D[r // 2] * D[s // 2] * inv[r] * inv[s]
        v[r // 2] = (v[r // 2] - t) % p
        v[s // 2] = -v[r // 2] % p
    row = coeffs(p, n, v, False, F, I, inv, B)
    for l in range(3, n - 1, 2):
        s = p - l
        r = m + P - s
        assert row[(l - 3) // 2] == n * m * F[r] * F[s] * inv[4] * C[r // 2] % p, (
            p,
            n,
            l,
        )
    assert sum(row) % p == 0, (p, n, "line")
    assert (
        sum(
            w * (pow(2, p - l, p) - 1) * (pow(3, p - l, p) - 1)
            for l, w in zip(range(3, P, 2), row, strict=True)
        )
        % p
        == 0
    ), (p, n, "pair")
    return row, ranks


def compare(p, jobs, qs, check):
    from lifted import equations, families
    from quadratic import find, supplements
    from auxiliary import additional

    _, _, B = series(p)
    syms, _ = families(p, [p - 1 - i for i in range(2, p - 1, 2) if not B[i]])
    calls = 0
    for n in jobs:
        if not B[n]:
            continue
        row, ranks = solve(p, n, qs, check)
        ref, _ = equations(p, n, syms, False)
        if ref is None:
            assert n * 2 == p + 1
            args = [v for q in (5, 7) if (v := find(p, q))]
            extra = list(supplements(p, args)) if args else []
            ref, _ = equations(p, n, syms, False, extra)
            if ref is None:
                ref, _ = equations(p, n, syms, False, extra, additional(p))
        assert row == ref, (p, n, row, ref)
        if not check:
            print("exceptional", p, n, *ranks, flush=True)
        calls += 1
    return calls


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    total = 0
    for p in range(11, 90, 2):
        if fmpz(p).is_prime():
            total += compare(p, range(8, p - 2, 2), (1, 2, 3, 5, 7), True)
    print("ordinary", total, flush=True)
    for p in (139, 211, 283, 307, 523, 547, 571, 739, 787, 811, 859, 883, 907):
        total += compare(p, [p // 2 + 1], (1, 2, 3, 5, 7, 11, 13, 17, 19), False)
    print("total", total)
