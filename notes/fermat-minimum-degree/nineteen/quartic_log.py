from itertools import product
import numpy as np
from quartic_local import FORM, O, P, arc, chart, mul, sections


def unique_kernel(a, p, mod):
    a = a.copy() % mod
    k = 0
    leads = []
    for j in range(a.shape[1]):
        cand = np.flatnonzero(a[k:, j] % p)
        if len(cand) == 0:
            continue
        h = k + int(cand[0])
        a[[k, h]] = a[[h, k]]
        a[k] = a[k] * pow(int(a[k, j]), -1, mod) % mod
        coeff = a[:, j].copy()
        coeff[k] = 0
        a = (a - coeff[:, None] * a[k]) % mod
        leads.append(j)
        k += 1
    assert k == a.shape[1] - 1
    f = next(j for j in range(a.shape[1]) if j not in leads)
    v = np.zeros(a.shape[1], dtype=np.int64)
    v[f] = 1
    v[leads] = -a[:k, f] % mod
    assert not np.any((a @ v) % mod)
    return v


def residual(N, p, prec):
    M = p**prec
    n = N + 2
    ord0 = 3 * n + N - 1
    od = tuple(s % p for s in O)
    pd = tuple(s % p for s in P)
    A = sections(od, p, M, n, ord0 + prec + 1)
    h = unique_kernel(A[:ord0], p, M)
    ao = list(map(int, (A[ord0:] @ h) % M))
    ap = list(map(int, (sections(pd, p, M, n, 2 * prec + 2) @ h) % M))
    assert (
        ao[0] % p == 0 and ao[1] % p and ap[0] % p == 0 and ap[1] % p == 0 and ap[2] % p
    )
    roots = [0]
    pairs = [(0, 0)]
    for k in range(1, prec):
        d = p**k
        m = p * d
        candidates = [r + i * d for r in roots for i in range(p)]
        roots = [
            v
            for v in candidates
            if sum(c * pow(v, j, m) for j, c in enumerate(ao)) % m == 0
        ]
        lifts = []
        for a, b in pairs:
            for i, j in product(range(p), repeat=2):
                c1, c2 = a + i * d, b + j * d
                U, V = 0, 0
                for c in reversed(ap):
                    U, V = (c - c2 * V) % m, (U - c1 * V) % m
                if (U, V) == (0, 0):
                    lifts.append((c1, c2))
        pairs = lifts
        assert len(roots) == len(pairs) == 1
    return roots[0], *pairs[0]


def derivatives(pt, p, M, N):
    fixed, dep, free = chart(pt, p)
    pp = tuple(x % p for x in pt)
    series = arc(pp, p, M, N)
    d = np.zeros(N + 1, dtype=np.int64)
    for m, c in FORM.items():
        if not m[dep]:
            continue
        a = np.array([c * m[dep]])
        for i, j in enumerate(m):
            for _ in range(j - int(i == dep)):
                a = mul(a, series[i], N, M)
        d[: len(a)] = (d[: len(a)] + a) % M
    inv = np.zeros(N + 1, dtype=np.int64)
    inv[0] = pow(int(d[0]), -1, M)
    for j in range(1, N + 1):
        inv[j] = -int(d[1 : j + 1] @ inv[j - 1 :: -1]) * int(inv[0]) % M
    perm = (free, dep, fixed)
    sgn = (-1) ** sum(i > j for k, i in enumerate(perm) for j in perm[k + 1 :])
    return [[int(x) * sgn for x in mul(r, inv, N, M)] for r in series]


def divmodp(num, den, p, mod):
    while den % p == 0:
        assert num % p == 0
        num //= p
        den //= p
    return num * pow(den, -1, mod) % mod


def check_quartic_logs():
    p = 3
    prec = 8
    M = p**prec
    m = 81
    n = 24
    u, c1, c2 = residual(28, p, prec)
    assert (u, c1, c2) == (4941, 2688, 2493)
    op = derivatives(O, p, M, n)
    pp = derivatives(P, p, M, n)
    powers = [2, -c1]
    for j in range(2, n + 1):
        powers.append((-c1 * powers[-1] - c2 * powers[-2]) % M)
    log = [
        sum(
            divmodp(op[i][j - 1] * pow(u, j, M) + pp[i][j - 1] * powers[j], j, p, 3 * m)
            for j in range(1, n + 1)
        )
        % (3 * m)
        for i in range(3)
    ]
    assert log == [240, 57, 18]
    assert any(z % 9 for z in log) and not any(z % 3 for z in log)
    direction = [z // 3 for z in log]
    for pt, ds in [(P, pp), (O, op)]:
        for mod in (3, 9, 27, 81):
            good = []
            for v in range(0, 3 * mod, 3):
                tangent = [
                    sum(
                        divmodp(ds[i][j - 1] * v ** (j - 1), j, 3, mod)
                        for j in range(1, n + 1)
                    )
                    % mod
                    for i in range(3)
                ]
                if all(
                    (a * tangent[j] - direction[j] * tangent[i]) % mod == 0
                    for i, a in enumerate(direction)
                    for j in range(3)
                ):
                    good.append(v)
            expected = (
                [0, 3, 6]
                if pt == P and mod == 3
                else [6, 15, 24]
                if pt == P and mod == 9
                else []
            )
            assert good == expected
