"""Congruence classes from the degree-513 Hermitian cover in characteristic two."""

from flint import nmod_poly
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "seventeen"))
from local17 import field, chart, MODULI, PERMS
from functools import cache


@cache
def triples(k):
    return tuple(
        (i, j, 19 - i - j)
        for i in range(1, 19)
        for j in range(1, 19 - i)
        if j % 19 == k * i % 19
    )


class JetRing:
    """Truncated parameter series over the degree-n unramified ring modulo m."""

    def __init__(self, n, m, L):
        self.n = n
        self.m = m
        self.L = L
        self.zero = tuple(nmod_poly([], m) for _ in range(n))
        self.one = (nmod_poly([1], m),) + self.zero[1:]
        self.t = (nmod_poly([0, 1], m),) + self.zero[1:]
        self.exp = ((1 << n) - 1) * m * (1 << (L - 1).bit_length())
        self.red = [j for j in range(n) if MODULI[n] >> j & 1]

    def add(self, *zs):
        return tuple(sum((x[j] for x in zs), self.zero[0]) for j in range(self.n))

    def neg(self, z):
        return tuple(-x for x in z)

    def sub(self, x, y):
        return tuple(a - b for a, b in zip(x, y))

    def mul(self, a, b):
        n = self.n
        arr = [self.zero[0]] * (2 * n - 1)
        for i, x in enumerate(a):
            if not x:
                continue
            for j, y in enumerate(b):
                if y:
                    arr[i + j] = arr[i + j] + x.mul_low(y, self.L)
        for j in range(2 * n - 2, n - 1, -1):
            if arr[j]:
                for i in self.red:
                    arr[j - n + i] = arr[j - n + i] - arr[j]
        return tuple(arr[:n])

    def pow(self, x, e):
        y = self.one
        while e:
            if e & 1:
                y = self.mul(y, x)
            e >>= 1
            if e:
                x = self.mul(x, x)
        return y

    def const(self, x):
        return tuple(nmod_poly([x >> i & 1], self.m) for i in range(self.n))

    def teich(self, x):
        return self.pow(self.const(x), 1 << (self.n * 3))

    def convert(self, poly, lo, den):
        """Take a coefficient window and divide its integer representatives."""
        return tuple(
            nmod_poly(
                [(int(c) // den) % self.m for c in f.coeffs()[lo : lo + self.L]], self.m
            )
            for f in poly
        )

    def at(self, f, j):
        return sum((int(p[j]) & 1) << i for i, p in enumerate(f))


@cache
def class_vector(P, k, level=1):
    """Six projected Abel images using the Hermitian tangent sections at P."""
    n, xyz = P
    a, b, c = chart(xyz)
    F = field(n)
    if 0 in xyz:
        assert n == 1
        return 0
    assert level in (1, 2)
    L = 513 * (1 << (level - 1))
    m = 1 << (level + 1)
    ring = JetRing(n, m, 2 * L)
    A = ring.teich(F.power(xyz[a], 19))
    B = ring.teich(F.power(xyz[b], 19))
    u = ring.add(ring.one, ring.t)
    Y = ring.mul(
        ring.neg(ring.add(ring.one, ring.mul(A, ring.pow(u, 513)))),
        ring.pow(B, ring.exp - 1),
    )
    V = ring.pow(Y, pow(513, -1, m * (1 << (2 * L - 1).bit_length())))
    assert ring.pow(V, 513) == Y
    high = ring.add(ring.one, ring.mul(A, u), ring.mul(B, V))
    if 9 % n:
        exp = 1 << ((-9) % n)
        low = ring.add(
            ring.one, ring.mul(ring.pow(A, exp), u), ring.mul(ring.pow(B, exp), V)
        )
        high = ring.mul(high, low)
    g = ring.pow(high, 1 << (level - 1))
    assert all(all(int(e) % (m // 2) == 0 for e in f.coeffs()[:L]) for f in g), P
    r = JetRing(n, 2, L)
    unit = r.convert(g, L, 1)
    err = r.convert(g, 0, m // 2)
    u2 = r.convert(u, 0, 1)
    v2 = r.convert(V, 0, 1)
    assert r.at(unit, 0)
    polar = r.mul(err, r.pow(unit, r.exp - 1))
    us = {i: r.pow(u2, 27 * i - 1) for i in range(1, 18)}
    vs = {j: r.pow(v2, (27 * (j - 19)) % r.exp) for j in range(1, 18)}
    out = 0
    saved = {}
    for s, perm in enumerate(PERMS):
        for j, t in enumerate(triples(k)):
            i1, i2 = t[perm.index(a)], t[perm.index(b)]
            key = i1, i2
            if key not in saved:
                const = F.product(F.power(xyz[a], i1), F.power(xyz[b], i2 - 19))
                ser = r.mul(polar, r.mul(us[i1], vs[i2]))
                saved[key] = F.traces[F.product(const, r.at(ser, L - 1))]
            out |= saved[key] << (9 * s + j)
    return out
