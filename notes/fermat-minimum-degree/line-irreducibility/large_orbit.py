"""First log digit on the two degree-27 line factors in characteristic two."""

from functools import cache
from itertools import product
from flint import nmod_poly


class PolynomialField:
    """Binary polynomial arithmetic without tables of size 2^degree."""

    def __init__(self, modulus):
        self.degree = modulus.degree()
        self.modulus = sum(int(c) << i for i, c in enumerate(modulus.coeffs()))
        self.trace_mask = 0
        for i in range(self.degree):
            x, value = 1 << i, 0
            for _ in range(self.degree):
                value ^= x
                x = self.product(x, x)
            assert value in (0, 1)
            self.trace_mask |= value << i

    def product(self, a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a >> self.degree:
                a ^= self.modulus
        return z

    @cache
    def power(self, a, n):
        if not a:
            assert n >= 0
            return int(n == 0)
        n %= (1 << self.degree) - 1
        z = 1
        while n:
            if n & 1:
                z = self.product(z, a)
            a = self.product(a, a)
            n >>= 1
        return z

    def trace(self, x):
        return (self.trace_mask & x).bit_count() % 2


def distinguished_reduction(sieve, project):
    t = nmod_poly([0, 1], 2)
    factors = (t**59 + 1 + (1 + t) ** 59).factor()[1]
    assert sorted((h.degree(), m) for h, m in factors) == [
        (1, 1),
        (1, 1),
        (2, 1),
        (27, 1),
        (27, 1),
    ]
    h1, h2 = [h for h, m in factors if h.degree() == 27]
    assert h1(t + 1) == h2
    field = PolynomialField(h1)
    small = [((1, xyz), 1) for xyz in ((1, 0, 1), (0, 1, 1), (1, 1, 0))]
    small.append(((2, (2, 3, 1)), 1))
    for x in (2, 3):
        pt = (27, (x, 1 ^ x, 1))
        offset = project(sieve.offset(pt, modulus_bits=field.modulus))
        large_cols = [
            project(c) for c in sieve.simple_columns(pt, True, residue_field=field)
        ]
        for flags in product((0, 1), repeat=4):
            d = 27 + sum(j * place[0] for j, (place, m) in zip(flags, small))
            if d > 29:
                continue
            cols = list(large_cols)
            for flag, (place, m) in zip(flags, small):
                if flag:
                    cols.extend(project(v) for v in sieve.columns(place, 1, True))
            assert sieve.remainder(offset, sieve.basis(cols)), (pt, d, flags)
