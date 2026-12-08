"""Rank-one sieve on the canonical plane quartic C19."""

from functools import cache
from math import ceil
from itertools import product
import numpy as np

FORM = {
    (3, 0, 1): 1,
    (0, 4, 0): 1,
    (1, 3, 0): 1,
    (0, 3, 1): 2,
    (0, 2, 2): 2,
    (1, 0, 3): -2,
    (1, 2, 1): -2,
    (0, 0, 4): 1,
    (1, 1, 2): -4,
    (2, 0, 2): 3,
    (2, 1, 1): -2,
}
O = (1, 0, 0)
P = (-1, 1, 0)


def value(pt, form=FORM):
    return sum(
        co * x**i * y**j * z**k for (i, j, k), co in form.items() for x, y, z in [pt]
    )


def partial(pt, i):
    f = {}
    for m, c in FORM.items():
        if m[i]:
            u = list(m)
            u[i] -= 1
            f[tuple(u)] = m[i] * c
    return value(pt, f)


def points(p):
    return [
        v
        for v in [(a, b, 1) for a, b in product(range(p), repeat=2)]
        + [(a, 1, 0) for a in range(p)]
        + [O]
        if value(v) % p == 0
    ]


def chart(pt, p):
    fixed = next(i for i in (2, 1, 0) if pt[i] % p)
    dep = next(i for i in range(3) if i != fixed and partial(pt, i) % p)
    return fixed, dep, 3 - dep - fixed


def lifted_center(pt, p, mod):
    if pt == tuple(x % p for x in P):
        return P
    center = list(pt)
    _, dep, _ = chart(pt, p)
    center[dep] = (
        center[dep] - value(center) * pow(partial(center, dep), -1, mod)
    ) % mod
    while value(center) % mod:
        center[dep] = (
            center[dep] - value(center) * pow(partial(center, dep), -1, mod)
        ) % mod
    return tuple(center)


def mul(a, b, deg, mod):
    return np.convolve(a, b)[: deg + 1] % mod


@cache
def arc(pt, p, mod, deg):
    center = lifted_center(pt, p, mod)
    fixed, dep, free = chart(center, p)
    pol = np.zeros((3, deg + 1), dtype=np.int64)
    pol[:, 0] = center
    if deg:
        pol[free, 1] = 1
    du = pow(partial(center, dep), -1, mod)
    for n in range(1, deg + 1):
        powers = []
        for row in pol:
            a = [np.array([1])]
            for k in range(4):
                a.append(mul(a[-1], row[: n + 1], n, mod))
            powers.append(a)
        v = 0
        for m, c in FORM.items():
            a = np.array([1])
            for i in range(3):
                a = mul(a, powers[i][m[i]], n, mod)
            if len(a) > n:
                v += c * int(a[n])
        pol[dep, n] = -v * du % mod
    return pol


@cache
def sections(pt, p, mod, n, s):
    pol = arc(pt, p, mod, s)
    basis = [(i, j, n - i - j) for j in range(min(3, n) + 1) for i in range(n - j + 1)]
    powers = []
    for row in pol:
        a = [np.array([1] + [0] * s)]
        for k in range(n):
            a.append(mul(a[-1], row, s, mod))
        powers.append(a)
    out = []
    for i, j, k in basis:
        out.append(mul(mul(powers[0][i], powers[1][j], s, mod), powers[2][k], s, mod))
    return np.array(out).T


def primitive(rows, p, mod):
    a = rows.copy() % mod
    n, width = a.shape
    k = 0
    leads = []
    for j in range(width):
        cand = np.flatnonzero(a[k:, j] % p)
        if not len(cand):
            continue
        h = k + int(cand[0])
        a[[k, h]] = a[[h, k]]
        a[k] = (a[k] * pow(int(a[k, j]), -1, mod)) % mod
        coeff = a[:, j].copy()
        coeff[k] = 0
        a = (a - coeff[:, None] * a[k]) % mod
        k += 1
        leads.append(j)
    if k == width:
        return False
    assert k == width - 1, (k, width)
    f = next(j for j in range(width) if j not in leads)
    return not np.any(a[k:, f])


def equivalent(pt, u, k, p, order):
    """Test order times ([Q-O]-k[P-O]) by vanishing of plane sections."""
    mod = p * p
    n = max(1, k * order, ceil((1 - k) * order / 3))
    # Work with the hyperplane divisor 3O+P cut out by z=0.
    clusters = {}

    def add(v, m, u):
        key = tuple(t % p for t in v)
        s, off = clusters.get(key, (0, 0))
        clusters[key] = (s + m, off + m * u)

    add(O, 3 * n + (k - 1) * order, 0)
    add(P, n - k * order, 0)
    add(pt, order, u)
    rows = []
    for v, (s, off) in clusters.items():
        if not s:
            continue
        tab = sections(v, p, mod, n, s)
        mats = tab[:s].copy()
        mats[-1] = (mats[-1] + off * tab[s]) % mod
        rows.append(mats)
    return primitive(np.vstack(rows), p, mod)
