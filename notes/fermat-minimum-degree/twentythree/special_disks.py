"""Higher-order logarithm tests for singular disks at Fermat exponent 23."""

from fractions import Fraction
from functools import cache

from cusp_orbits import DEEP_DIRECTIONS, lower_power
from local17 import chart
from sections import PERMS, WEIGHTS, field
from verify17 import basis, remainder

FIRST = (1399, 1071)
ROWS = tuple(tuple(w[p.index(a)] for a in range(3)) for p in PERMS for w in WEIGHTS)
ALL_UNITS = (1 << 2047) - 1


def v2(n):
    assert n
    return (n & -n).bit_length() - 1


def directions(pair):
    return tuple(w << (11 * block) for block in range(6) for w in pair)


def check_missing_jet(D, columns):
    """The weight-thirteen tangent is obstructed to second order."""
    ((cusp, _),) = [(p, m) for p, m in D if p[0] == 1 and m >= 13]
    free, dep, _ = chart(cusp[1])
    jets = []
    for p, m in D:
        cs = columns(p, m)
        if p == cusp:
            assert cs[12] == 0
            cs = cs[:12] + cs[13:]
        jets.extend(cs)
    for pair in (FIRST, DEEP_DIRECTIONS):
        rows = directions(pair) + tuple(jets)
        plane = basis(rows)
        assert len(plane) == len(rows), D
    half26 = quartic52 = 0
    for bit, w in enumerate(ROWS):
        i, j = w[free], w[dep]
        if i == 3:
            assert not (j - 23) % 2
            half26 |= (((j - 23) // 2) % 2) << bit
        if i == 6:
            a = (j - 23) * pow(23, -1, 4) % 4
            quartic52 |= ((a * (a - 1) // 2) % 2) << bit
    assert remainder(half26, plane) and remainder(half26 ^ quartic52, plane), D


@cache
def trace_mask(z, i, j):
    ff = field(11)
    c = ff.power(z, j - 23)
    return sum(
        ff.traces[ff.product(c, ff.power(u, i))] << (u - 1) for u in range(1, 2048)
    )


@cache
def tangent(z, digit):
    return sum(
        ((trace_mask(z, i, j) >> (digit - 1)) & 1) << bit
        for bit, (i, j, _) in enumerate(ROWS)
        if i == 1
    )


@cache
def allowed_digits(z, active_weights, generators):
    """Impose every binary equation in the quotient simultaneously on all units."""
    span = basis(generators)
    if len(span) != len(generators):
        return ALL_UNITS
    constraints = {}
    for bit, (i, j, _) in enumerate(ROWS):
        if i not in active_weights:
            continue
        residual = remainder(1 << bit, span)
        traces = trace_mask(z, i, j)
        while residual:
            pivot = residual & -residual
            constraints[pivot] = constraints.get(pivot, 0) ^ traces
            residual ^= pivot
    possible = ALL_UNITS
    for forbidden in constraints.values():
        possible &= ~forbidden
    return possible


def first_digits(D, z, shallow, columns):
    """Identify elementary coefficients forced to vanish at the cusp depth."""
    pad = [c for p, m in D for c in columns(p, m)]
    ambient = directions(FIRST if shallow else DEEP_DIRECTIONS)
    ambient += tuple(tangent(z, 1 << b) for b in range(11))
    forced = [
        bool(remainder(c, basis(ambient + tuple(pad[:b] + pad[b + 1 :]))))
        for b, c in enumerate(pad)
    ]
    increments = []
    start = 0
    for (n, _), m in D:
        increments.append(
            tuple(
                int(all(forced[start + j * n : start + (j + 1) * n])) for j in range(m)
            )
        )
        start += n * m
    return increments


@cache
def moment_bounds(increments, depth):
    """Bound each power sum divided by its exponent via the formal logarithm."""
    m = len(increments)
    cap = 16 * m
    inf = cap * (depth + 2) + 1
    previous = [0] + [inf] * cap
    best = [inf] * (cap + 1)
    for k in range(1, cap + 1):
        current = [inf] * (cap + 1)
        for l in range(k, min(cap, k * m) + 1):
            current[l] = min(
                previous[l - j] + depth + increments[j - 1]
                for j in range(1, min(m, l) + 1)
            )
            best[l] = min(best[l], current[l] - v2(k))
        previous = current
    return best


@cache
def cusp_column(p, l, mask):
    """Primitive reduction of a truncated differential coefficient column."""
    axis, dep, _ = chart(p[1])
    vals = []
    for b, w in enumerate(ROWS):
        i, j = w[axis], w[dep]
        if not ((mask >> b) & 1) or l < i or (l - i) % 23:
            continue
        coeff = Fraction(1)
        for h in range((l - i) // 23):
            coeff *= Fraction(j - 23 - 23 * h, 23 * (h + 1))
        vals.append((b, v2(coeff.numerator) - v2(coeff.denominator)))
    if not vals:
        return None
    level = min(v for _, v in vals)
    return level, sum(1 << b for b, v in vals if v == level)


def check_standard_padding(D, z, columns):
    # Before the large cusp moves, the first nonzero padding digit is impossible.
    pad = [c for p, m in D for c in columns(p, m)]
    for pair in (FIRST, DEEP_DIRECTIONS):
        rows = directions(pair) + tuple(pad)
        assert len(basis(rows)) == len(rows)
    shallow = first_digits(D, z, True, columns)
    deep = first_digits(D, z, False, columns)
    for depth in range(1, 66):
        possible = ALL_UNITS
        increments = shallow if depth == 1 else deep
        levels = [lower_power(i, depth) for i, _, _ in ROWS]
        for h in sorted({v for v in levels if v <= 7 * depth}):
            mask = sum(1 << b for b, v in enumerate(levels) if v >= h)
            weights = frozenset(w[0] for w, v in zip(ROWS, levels) if v == h)
            generators = [r & mask for r in directions(DEEP_DIRECTIONS)]
            for (p, m), inc in zip(D, increments):
                for l, v in enumerate(moment_bounds(inc, depth)[1:], 1):
                    if v > h:
                        continue
                    if p[0] == 1:
                        col = cusp_column(p, l, mask)
                        if col is not None and col[0] + v <= h:
                            generators.append(col[1])
                    else:
                        assert p[0] == 2
                        generators.extend(c & mask for c in columns(p, l)[-2:])
            possible &= allowed_digits(z, weights, tuple(generators))
            if not possible:
                break
        assert not possible, (D, z, depth, possible.bit_count())


def check_large_cusp(degree, divisors, columns, offset):
    assert degree in (13, 14)
    ff = field(11)
    z = next(z for z in range(2, 2048) if ff.power(z, 23) == 1)
    count = 0
    for D in divisors(degree - 11):
        for root in (z, ff.power(z, -1)):
            unusual = [(p, m) for p, m in D if p[0] > 2]
            if unusual:
                value = 0
                for p, m in unusual:
                    if m % 2:
                        value ^= offset(p)
                cs = [c for p, m in D for c in columns(p, m)]
                cs.extend(tangent(root, 1 << i) for i in range(11))
                assert remainder(value, basis(tuple(cs) + directions(FIRST)))
            else:
                check_standard_padding(D, root, columns)
            count += 3  # The three images of the large cusp under axis permutation.
    return count
