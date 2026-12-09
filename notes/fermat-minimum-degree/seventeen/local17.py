"""Exact finite-field and unramified jet calculations for the Fermat curve F_17."""

from functools import cache
from itertools import permutations

import numpy as np

# The residue field has its polynomial basis over F_2. The same monic
# polynomial with coefficients 0,1 defines its unramified lift over Z/2^s.
MODULI = (0, 2, 7, 11, 19, 37, 67, 131, 283, 515, 1033, 2053, 4179, 8219, 16427, 32771, 65581, 131081, 262153, 524327)
PERMS = tuple(permutations(range(3)))


@cache
def weights(quotient):
    triples = [
        (i, j, 17 - i - j)
        for i in range(1, 16)
        for j in range(1, 17 - i)
        if (j - quotient * i) % 17 == 0
    ]
    assert len(triples) == 8
    return [
        tuple(t[perm.index(k)] for k in range(3)) for perm in PERMS for t in triples
    ]


class Field:
    def __init__(self, degree):
        self.degree = degree
        self.order = (1 << degree) - 1
        for generator in range(1, self.order + 1):
            cycle = []
            value = 1
            while not cycle or value != 1:
                cycle.append(value)
                value = self.polynomial_product(value, generator)
                assert value and len(cycle) <= self.order
            if len(cycle) == self.order:
                break
        assert len(set(cycle)) == self.order
        self.exponents = cycle * 2
        self.logs = [0] * (1 + self.order)
        for i, value in enumerate(cycle):
            self.logs[value] = i
        self.traces = []
        for value in range(self.order + 1):
            result = 0
            for i in range(degree):
                result ^= self.power(value, 1 << i)
            assert result in (0, 1)
            self.traces.append(result)

    def polynomial_product(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a >> self.degree:
                a ^= MODULI[self.degree]
            b >>= 1
        return result

    def product(self, a, b):
        return self.exponents[self.logs[a] + self.logs[b]] if a and b else 0

    def power(self, a, n):
        if not a:
            assert n >= 0
            return int(n == 0)
        return self.exponents[self.logs[a] * n % self.order]


@cache
def field(degree):
    return Field(degree)


@cache
def places(degree):
    f = field(degree)
    roots = {}
    for x in range(f.order + 1):
        roots.setdefault(f.power(x, 17), []).append(x)
    points = {
        (x, y, 1) for x in range(f.order + 1) for y in roots.get(1 ^ f.power(x, 17), [])
    }
    points.update((x, 1, 0) for x in roots[1])
    result = []
    while points:
        p = next(iter(points))
        orbit = []
        while p not in orbit:
            orbit.append(p)
            p = tuple(f.power(v, 2) for v in p)
        assert p == orbit[0]
        if len(orbit) == degree:
            result.append((degree, min(orbit)))
        points.difference_update(orbit)
    return tuple(sorted(result))


def chart(xyz):
    free = xyz.index(0) if 0 in xyz else 0
    unit = next(i for i in (2, 1, 0) if i != free and xyz[i])
    assert xyz[unit] == 1
    return free, 3 - free - unit, unit


class Jets:
    """Coefficients in the unramified ring, truncated in a local parameter."""

    def __init__(self, degree, modulus, length):
        self.degree, self.modulus, self.length = degree, modulus, length
        self.one = np.zeros((length, degree), dtype=np.int64)
        self.one[0, 0] = 1
        # First kill the nilpotent parameter modulo 2, then lift to the modulus.
        self.principal_exponent = modulus * (1 << (length - 1).bit_length())
        self.exponent = ((1 << degree) - 1) * self.principal_exponent

    def product(self, a, b):
        n, length = self.degree, self.length
        middle = np.zeros((2 * n - 1, length), dtype=np.int64)
        for i in range(n):
            for j in range(n):
                middle[i + j] += np.convolve(a[:, i], b[:, j])[:length]
        # Reduce after every elimination to keep all intermediate integers small.
        for j in range(2 * n - 2, n - 1, -1):
            top = middle[j] % self.modulus
            for i in range(n):
                if MODULI[n] >> i & 1:
                    middle[j - n + i] -= top
        return middle[:n].T % self.modulus

    def power(self, a, exponent):
        assert exponent >= 0
        result = self.one
        while exponent:
            if exponent & 1:
                result = self.product(result, a)
            exponent >>= 1
            if exponent:
                a = self.product(a, a)
        return result

    def constant(self, residue):
        element = self.one.copy()
        element[0] = [(residue >> i) & 1 for i in range(self.degree)]
        return element


def pack(vector):
    return sum((int(v) & 1) << i for i, v in enumerate(vector))


def local_powers(place, modulus, length, max_degree, center=None):
    n, xyz = place
    a, b, _ = chart(xyz)
    ring = Jets(n, modulus, length)
    u = ring.constant(xyz[a])
    if center is not None:
        u[0] = center
        assert pack(u[0]) == xyz[a]
    if length > 1:
        u[1, 0] = 1
    initial = ring.constant(xyz[b])
    right = (-ring.one - ring.power(u, 17)) % modulus
    ratio = ring.product(right, ring.power(initial, (-17) % ring.exponent))
    exponent = pow(17, -1, ring.principal_exponent)
    v = ring.product(initial, ring.power(ratio, exponent))
    assert np.array_equal(ring.power(v, 17), right)
    up, vp = [ring.one], [ring.one]
    for _ in range(max_degree):
        up.append(ring.product(up[-1], u))
        vp.append(ring.product(vp[-1], v))
    return ring, up, vp


def norm_line(place):
    n, xyz = place
    f = field(n)
    a, b, c = chart(xyz)
    coeffs = {(0, 0): 1}
    for _ in range(n):
        s, t, h = [f.power(xyz[i], 16) for i in (a, b, c)]
        new = {}
        for (i, j), v in coeffs.items():
            for mon, w in [((i + 1, j), s), ((i, j + 1), t), ((i, j), h)]:
                new[mon] = new.get(mon, 0) ^ f.product(v, w)
        coeffs = new
        xyz = tuple(f.power(z, 2) for z in xyz)
    assert all(v in (0, 1) for v in coeffs.values())
    return [mon for mon, v in coeffs.items() if v]


def differential_series(place, length, up, vp, quotient):
    n, xyz = place
    a, b, _ = chart(xyz)
    ring = Jets(n, 2, length)
    inverse = ring.power(vp[1][:length] % 2, ring.exponent - 1)
    powers = [ring.one]
    for _ in range(17):
        powers.append(ring.product(powers[-1], inverse))
    return [
        ring.product(up[w[a] - 1][:length] % 2, powers[17 - w[b]])
        for w in weights(quotient)
    ]


@cache
def class_data(place, multiplicity, quotient=3, level=1, center=None):
    """Serre-dual coordinates of 17 * 2^(level-1) times the centered class,
    and columns for the differential on the symmetric power, in six blocks."""
    n, _ = place
    f = field(n)
    exponent = 1 << (level - 1)
    length, modulus = 17 * exponent, 1 << (level + 1)
    ring, up, vp = local_powers(place, modulus, 2 * length, max(17, n), center)
    section = np.zeros_like(ring.one)
    for i, j in norm_line(place):
        section += ring.product(up[i], vp[j])
    section = ring.power(section % modulus, exponent)
    assert not np.any(section[:length] % (modulus // 2))
    error = list(map(pack, section[:length] // (modulus // 2)))
    unit = list(map(pack, section[length:]))
    assert unit[0]
    inverse = f.power(unit[0], -1)
    polar = []
    for k, v in enumerate(error):
        for j in range(k):
            v ^= f.product(polar[j], unit[k - j])
        polar.append(f.product(v, inverse))
    offset = 0
    columns = [0] * (multiplicity * n)
    for i, series in enumerate(differential_series(place, length, up, vp, quotient)):
        coeffs = list(map(pack, series))
        residue = sum(
            f.traces[f.product(x, y)] for x, y in zip(polar, reversed(coeffs))
        )
        offset |= (residue % 2) << i
        for j, v in enumerate(coeffs[:multiplicity]):
            for s in range(n):
                columns[j * n + s] |= f.traces[f.product(v, 1 << s)] << i
    return offset, tuple(columns)


def quintic_direction(level):
    """The degree-five divisor with v^5+v^3+1=0 and t=(1-v^2+2v^3)/v."""
    f = field(5)
    m = 1 << (level + 1)
    r = Jets(5, m, 1)
    root = next(z for z in range(32) if 1 ^ f.power(z, 3) ^ f.power(z, 5) == 0)
    v = r.constant(root)
    for _ in range(level + 1):
        error = r.power(v, 5) + r.power(v, 3) + r.one
        derivative = 5 * r.power(v, 4) + 3 * r.power(v, 2)
        v = (v - r.product(error % m, r.power(derivative % m, r.exponent - 1))) % m
    assert not np.any((r.power(v, 5) + r.power(v, 3) + r.one) % m)
    t = r.product(
        (r.one - r.power(v, 2) + 2 * r.power(v, 3)) % m, r.power(v, r.exponent - 1)
    )
    assert not np.any((r.power(v, 17) - r.product(t, r.one - t)) % m)
    x = r.power((-t) % m, pow(17, -1, r.exponent))
    y = r.product(v, r.power(x, r.exponent - 1))
    point = (5, (pack(x[0]), pack(y[0]), 1))
    return class_data(point, 1, 1, level, tuple(x[0]))[0] & 255
