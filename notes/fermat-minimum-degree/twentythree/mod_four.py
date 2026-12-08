"""Arithmetic modulo four in an unramified extension using [a] + 2[b]."""

from functools import cache

from sections import PERMS, WEIGHTS, field


class ModFour:
    def __init__(self, n):
        self.ff = field(n)
        self.n = n
        self.one = (1, 0)

    def add(self, x, y):
        ff = self.ff
        a, b = x
        c, d = y
        return a ^ c, b ^ d ^ ff.power(ff.product(a, c), 1 << (self.n - 1))

    def neg(self, x):
        a, b = x
        return a, a ^ b

    def mul(self, x, y):
        a, b = x
        c, d = y
        times = self.ff.product
        return times(a, c), times(a, d) ^ times(b, c)

    def power(self, x, e):
        a, b = x
        return (
            self.ff.power(a, e),
            self.ff.product(b, self.ff.power(a, e - 1)) if e % 2 else 0,
        )

    def root23(self, x):
        return self.power(x, pow(23, -1, 2 * self.ff.order))

    def canonical_root(self, a, coeffs):
        """Simple root with given residue of a polynomial with zero-one coefficients."""
        val = (0, 0)
        slope = 0
        for i, c in enumerate(coeffs):
            if c:
                val = self.add(val, (self.ff.power(a, i), 0))
                if i % 2:
                    slope ^= self.ff.power(a, i - 1)
        assert val[0] == 0 and slope
        return a, self.ff.product(val[1], self.ff.power(slope, -1))

    def polynomial_lift(self, a):
        """Same coefficient-wise lift as JetRing.const in the polynomial basis."""
        from local17 import MODULI

        mod = MODULI[self.n]
        gen = self.canonical_root(2, [(mod >> i) & 1 for i in range(self.n + 1)])
        x = (0, 0)
        for i in range(self.n):
            if (a >> i) & 1:
                x = self.add(x, self.power(gen, i))
        assert x[0] == a
        return x


@cache
def ring(n):
    return ModFour(n)


@cache
def minpoly_key(n, a):
    ff = field(n)
    orbit = {ff.power(a, 1 << i) for i in range(n)}
    assert len(orbit) == n
    return min(orbit)


@cache
def differential_values(n, a):
    ff = field(n)
    x = ff.power(a, pow(23, -1, ff.order))
    y = ff.power(1 ^ a, pow(23, -1, ff.order))
    return tuple(
        ff.product(ff.power(x, i - 23), ff.power(y, j - 23)) for i, j, _ in WEIGHTS
    )


def trace_digit(n, a, dt):
    ff = field(n)
    return sum(
        ff.traces[ff.product(dt, f)] << k
        for k, f in enumerate(differential_values(n, a))
    )


def projected_offset(P, first_offset, polynomial):
    n, xyz = P
    r = ring(n)
    x = r.polynomial_lift(xyz[0])
    y = r.root23(r.neg(r.add(r.one, r.power(x, 23))))
    assert y[0] == xyz[1]
    xyz = (x, y, r.one)
    result = 0
    for i, (j, _, k) in enumerate(PERMS):
        t = r.neg(r.power(r.mul(xyz[j], r.power(xyz[k], -1)), 23))
        a = t[0]
        key = minpoly_key(n, a)
        t0 = r.canonical_root(a, polynomial(n, key))
        row = first_offset(n, key) ^ trace_digit(n, a, t[1] ^ t0[1])
        result |= row << (11 * i)
    return result
