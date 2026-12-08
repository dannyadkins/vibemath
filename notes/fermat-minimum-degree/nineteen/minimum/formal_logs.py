"""Symmetric local integrals of the permuted quotient differentials."""

from functools import cache
from itertools import combinations_with_replacement, permutations
from collections import Counter
from math import prod, factorial
import numpy as np
from hermitian import MODULI, chart
from local17 import Jets
from verify17 import basis
from quartic_centers import log_direction

C0 = (1, (0, 1, 1))
C1 = (1, (1, 0, 1))
C2 = (1, (1, 1, 0))
T = (2, (2, 3, 1))
A = (3, (2, 7, 1))
B = (3, (3, 4, 1))


# p-adic integrals of all permuted quotient forms (one copy of each triple).
@cache
def base(k):
    return tuple(
        (a, b, 19 - a - b)
        for a in range(1, 18)
        for b in range(1, 19 - a)
        if b % 19 == k * a % 19
    )


perms = tuple(permutations(range(3)))


@cache
def weights(k):
    return sorted(
        {tuple(w[p.index(j)] for j in range(3)) for w in base(k) for p in perms}
    )


def v2(z):
    return (z & -z).bit_length() - 1


def trace(n):
    # Trace of the powers of the residue polynomial generator over Z_2, by Newton.
    a = [n]
    for j in range(1, n):
        a.append(
            -sum((MODULI[n] >> (n - i) & 1) * a[j - i] for i in range(1, j))
            - j * (MODULI[n] >> (n - j) & 1)
        )
    return a


@cache
def jets(P, L, m, K, origin=None):
    n, xyz = P
    a, b, c = chart(xyz)
    r = Jets(n, m, L)
    u = r.constant(xyz[a])

    if origin is not None:
        u[0] = origin
    if L > 1:
        u[1, 0] = 1
    v = r.power((-r.one - r.power(u, 19)) % m, pow(19, -1, r.exponent))
    us = [r.one]
    vs = [r.one]
    inv = r.power(v, r.exponent - 1)
    for i in range(18):
        us.append(r.product(us[-1], u))
        vs.append(r.product(vs[-1], inv))
    sign = (-1) ** sum(
        x > y for j, x in enumerate((a, b, c)) for y in (a, b, c)[j + 1 :]
    )
    return (
        np.array([sign * r.product(us[w[a] - 1], vs[19 - w[b]]) for w in weights(K)])
        % m
    )


@cache
def power_rows(n, m, l):
    # Expand the products of (sum_i a_i theta^i) represented as monomials in scalar digits.
    cols = {}
    mod = 2**12
    for inds in combinations_with_replacement(range(m * n), l):
        js = tuple(i // n for i in inds)
        deg = sum(j + 1 for j in js)
        ct = Counter(inds)
        # Newton power sum / degree from -log(1+sum c_i T^i). Centered elementary coordinates use signed coefficients of monic polynomial.
        num = (-1) ** l * factorial(l - 1)
        den = prod(factorial(q) for q in ct.values())
        t = v2(abs(num)) - v2(den)
        u = (num // (1 << v2(abs(num)))) * pow(den >> v2(den), -1, mod) % mod
        exp = sum(i % n for i in inds)
        cols[inds] = (deg, t, u, exp)
    return cols


@cache
def tracepowers(n, count, mod):
    seq = list(trace(n))
    for k in range(n, count):
        seq.append(-sum(seq[k - n + j] for j in range(n) if MODULI[n] >> j & 1))
    return [v % mod for v in seq]


@cache
def pol(P, m, k, h, depth, origin=None):
    # F(2^depth*z)/2^depth modulo 2^h, k quotient.
    n, _ = P
    md = 1 << h
    L = 2 * h + 3
    assert 1 <= h <= 9 and depth >= 1 and L // 2 >= h + 1
    valid = [l for l in range(1, L) if l * depth - v2(l) - depth < h]
    top = max(valid) * m
    js = jets(P, top, 1 << (h + 4), k, origin)
    rows = []
    groups = {}
    for l in valid:
        tracev = tracepowers(n, n * l + n, md)
        for inds, (deg, t, u, e) in power_rows(n, m, l).items():
            sh = (l - 1) * depth + t
            if sh >= h:
                continue
            vect = (js[:, deg - 1, :] @ np.array(tracev[e : e + n])) % md
            assert sh >= 0
            vect = vect * ((u << sh) % md) % md
            if np.any(vect):
                groups.setdefault(l, []).append((inds, vect))
    for l, terms in groups.items():
        ids, cs = zip(*terms)
        rows.append((np.array(ids, dtype=int), np.array(cs, dtype=np.int64)))
    return rows


def ev(poly, co, width, mod):
    out = np.zeros(width, dtype=np.int64)
    for ids, vs in poly:
        aa = np.ones(len(ids), dtype=np.int64)
        for j in range(ids.shape[1]):
            aa = (aa * co[ids[:, j]]) % mod
        out = (out + aa @ vs) % mod
    return out


def cycl(w):
    return min([w, w[1:] + w[:1], w[2:] + w[:2]])


def shape(D, ks, h, depth, orig=None):
    return [
        (
            sum(q[0] * t for q, t in D[:i]),
            p[0] * m,
            [pol(p, m, k, h, depth, (orig or {}).get(p)) for k in ks],
        )
        for i, (p, m) in enumerate(D)
    ]


def allv(z, sh, ks, mod):
    out = [np.zeros(len(weights(k)), dtype=np.int64) for k in ks]
    for i, d, pp in sh:
        for j, k in enumerate(ks):
            out[j] = (out[j] + ev(pp[j], z[i : i + d], len(out[j]), mod)) % mod
    return out


@cache
def idx(k, p):
    return [weights(k).index(tuple(w[p.index(i)] for i in range(3))) for w in base(k)]


def mat(v, k):
    return np.array([v[idx(k, p)] for p in perms])


def linear(v, mod):
    V = log_direction()
    a = base(7)
    abc = [(1, 7, 11), (2, 14, 3), (4, 9, 6)]
    direction = np.array([V[[cycl(t) for t in abc].index(cycl(w))] for w in a]) % mod
    j = list(direction % 2).index(1)
    m = mat(v, 7)[[0, 2], :]
    # choose reps identity and swap X,Y, which give the two distinct quotients.
    return ((direction[j] * m - m[:, j : j + 1] * direction) % mod).flatten()


def rank_at_most_two(v, mod, w):
    # necessary constraint on the reductions of an unknown Q2-subspace of dimension two
    piv = []
    v = v.copy() % mod
    while np.any(v):
        r, c = min(zip(*np.where(v != 0)), key=lambda rc: v2(int(v[rc])))
        t = v2(int(v[r, c]))
        div = 1 << t
        a = (v[r] // div) % (mod // div)
        a = a * pow(int(a[c]), -1, mod // div) % (mod // div)
        piv.append(sum((int(z) % 2) << j for j, z in enumerate(a)))
        if len(piv) > 2:
            return False
        v = (v - np.outer(v[:, c], a)) % mod
    return len(basis([w] + piv)) <= 2
