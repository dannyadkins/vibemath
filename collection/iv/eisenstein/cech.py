"""Four elliptic curves with the CNOT graph gluing. Integral Cech--Koszul calculation."""

from itertools import product
from collections import defaultdict
from functools import lru_cache
from math import prod

params = (3, 4, 5, 6)
# The first two factors have degree -2 for weight +1.
signs = (-2, -2, 2, 2)


def degrees(w, z, r):
    return tuple(w * signs[i] - z - 2 * ((r >> i) & 1) for i in range(4))


def clean(t):
    return {k: v for k, v in t.items() if v}


def scaled(t, c):
    return {k: c * v for k, v in t.items() if c * v}


def add(*ts):
    u = defaultdict(int)
    for t in ts:
        for k, v in t.items():
            u[k] += v
    return clean(u)


def minus(t):
    return scaled(t, -1)


def invert(m, n):
    return sum(((m >> i) & 1) * bin(n & ((1 << i) - 1)).count("1") for i in range(4))


def pc(m):
    return bin(m).count("1")


# key z,r,m,l,a with Koszul generator z at left, r the odd double-cover mask,
# m the Cech degree-one mask, l chart-one flags on remaining slots, a monomial exponents
@lru_cache(None)
def coords(m, l):
    return [(m >> i & 1, l >> i & 1) for i in range(4)]


@lru_cache(None)
def mulcharts(m, l, n, k):
    if m & n or l & n or m & ~k:
        return None
    if (l ^ k) & ~(m | n):
        return None
    return (m | n, (l | k) & ~(m | n), (-1) ** invert(m, n))


@lru_cache(None)
def branches(mask, ps):
    return [
        (b, prod(ps[i] if j == 2 else 1 for i, j in enumerate(b)))
        for b in product(*[(0, 2, 4) if mask >> i & 1 else (0,) for i in range(4)])
    ]


def mul(a, b):
    t = defaultdict(int)
    for (z, r, m, l, u), c in a.items():
        for (zz, s, n, k, v), d in b.items():
            if z * zz:
                continue
            p = mulcharts(m, l, n, k)
            if p is None:
                continue
            mm, ll, sgn = p
            cc = sgn * c * d * ((-1) ** (pc(m) * zz))
            if r & s:
                for (i, j, o, h), f in branches(r & s, params):
                    t[
                        z + zz,
                        r ^ s,
                        mm,
                        ll,
                        (
                            u[0] + v[0] + i,
                            u[1] + v[1] + j,
                            u[2] + v[2] + o,
                            u[3] + v[3] + h,
                        ),
                    ] += (
                        cc * f
                    )
            else:
                t[
                    z + zz,
                    r ^ s,
                    mm,
                    ll,
                    (u[0] + v[0], u[1] + v[1], u[2] + v[2], u[3] + v[3]),
                ] += cc
    return clean(t)


theta = [(i, j, i, i ^ j) for i, j in product(range(2), repeat=2)]


def theta_times(a):
    t = defaultdict(int)
    for (z, r, m, l, u), c in a.items():
        assert z == 1
        for v in theta:
            t[0, r, m, l, tuple(i + j for i, j in zip(u, v))] += c
    return clean(t)


def delta(a):
    t = defaultdict(int)
    for (z, r, m, l, u), c in a.items():
        for i in range(4):
            h = 1 << i
            if m & h:
                continue
            t[z, r, m | h, l & ~h, u] += c * (-1) ** (
                z + pc(m & (h - 1)) + (not (l & h))
            )
    return clean(t)


def diff(a):
    return add(delta(a), theta_times({k: c for k, c in a.items() if k[0]}))


def validate(a, w, total):
    for (z, r, m, l, u), c in a.items():
        assert pc(m) - z == total and m & l == 0
        for i, (d, v) in enumerate(zip(degrees(w, z, r), u)):
            if (m >> i) & 1:
                continue
            assert v <= d if (l >> i) & 1 else v >= 0, (z, r, m, l, u, i, d)
    return True


# a -> H Cech primitive and projection into the canonical tensor basis
reverse = False


def split(a, w, offset=0):
    h = defaultdict(int)
    co = defaultdict(int)
    for (z, r, m, l, u), c in a.items():
        free = 0
        for i, (d, v) in enumerate(zip(degrees(w, z - offset, r), u)):
            b = 1 << i
            if m & b:
                if d < v < 0:
                    continue
                # act on first nonharmonic degree-one factor, after projecting predecessors
                chart1 = v < 0 or (reverse and v <= d)
                term = c * (-1) ** (pc(m & (b - 1)) + (not chart1))
                left = free
                while True:
                    h[z, r, m ^ b, (l & ~free) | left | (b if chart1 else 0), u] += term
                    if not left:
                        break
                    left = (left - 1) & free
                break
            if not ((bool(l & b) != reverse) and 0 <= v <= d):
                break
            free |= b
        else:
            co[z, r, m, u] += c
    return clean(h), clean(co)


def rep(co):
    t = {}
    for (z, r, m, u), c in co.items():
        for l in range(16):
            if l & m == 0:
                t[z, r, m, l, u] = c
    return t


def primitive(a, w):
    assert validate(a, w, 2)
    assert not diff(a), "input not closed"
    eps = {k: c for k, c in a.items() if k[0]}
    plain = {k: c for k, c in a.items() if not k[0]}
    v, ob = split(eps, w)
    assert not ob, ob
    v = minus(v)
    u, res = split(add(plain, minus(theta_times(v))), w)
    result = add(v, u)
    assert validate(result, w, 1)
    assert add(diff(result), rep(res)) == a
    return result, res


# Graph generators, with slot 0 least significant.
Xgens = (0b1101, 0b1010)
Zgens = (0b0101, 0b1110)


def tangent(i, show=False):
    w = 1 if i < 2 else -1
    m = 3 if w == 1 else 12
    r = 1 << i
    ds = degrees(w, 1, r)
    mons = product(*(range(d + 1, 0) if d < 0 else range(0, d + 1) for d in ds))
    seen = set()
    out = []
    for v in mons:
        if v in seen or any(
            sum(v[j] + (i == j) for j in range(4) if g >> j & 1) % 2 for g in Zgens
        ):
            continue
        orbit = {}
        for g in (0, Xgens[0], Xgens[1], Xgens[0] ^ Xgens[1]):
            u = tuple(ds[j] - a if g >> j & 1 else a for j, a in enumerate(v))
            c = (-1) ** (pc(g & m) + pc(g & r))
            assert u not in seen
            seen.add(u)
            orbit[1, r, m, u] = c
        if show:
            print(i, orbit)
        boundary = rep(orbit)
        a, ob = split(theta_times(boundary), w)
        assert not ob, ob
        t = add(boundary, minus(a))
        assert validate(t, w, 1) and not diff(t)
        out.append(t)
    assert len(out) == 2
    return out


def scalar(ob, r):
    assert all(k[1] == r and k[2] == r for k in ob), ob
    return sum(ob.values())


def quadrics(basis):
    return [
        [
            [
                [
                    scalar(primitive(mul(x, y), 0)[1], (1 << i) | (1 << (j + 2)))
                    for y in basis[j + 2]
                ]
                for x in basis[i]
            ]
            for j in range(2)
        ]
        for i in range(2)
    ]


def combine(b, p):
    return add(*(scaled(t, c) for t, c in zip(b, p) if c))


cases = (((1, 0), (1, 1), (1, 0), (1, -3)), ((0, 1), (-3, 1), (0, 1), (1, 1)))
