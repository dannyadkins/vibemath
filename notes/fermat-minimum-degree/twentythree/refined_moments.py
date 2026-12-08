"""Propagate lower bounds for symmetric coordinates in the large-cusp disks."""

from functools import cache
from itertools import combinations_with_replacement

from sections import field
from special_disks import (
    ALL_UNITS,
    DEEP_DIRECTIONS,
    FIRST,
    ROWS,
    check_standard_padding,
    cusp_column,
    directions,
    first_digits,
    lower_power,
    tangent,
    trace_mask,
)
from verify17 import basis, remainder


# A pair (a,b) is a lower bound a+b*t, for every integer t >= 0.
# For a single fixed depth the slope b is zero.
def dominates(x, y):
    return x[0] >= y[0] and x[1] >= y[1]


def above(x, y):
    return x[0] > y[0] and x[1] >= y[1]


def lower_envelope(x, y):
    return min(x[0], y[0]), min(x[1], y[1])


@cache
def monomials(m):
    """Terms of length two through eight in -log(1+sum c_j T^j)."""
    result = []
    for k in range(2, 9):
        for parts in combinations_with_replacement(range(m), k):
            counts = tuple(parts.count(j) for j in range(m))
            # v2((k-1)! / product r_j!) by Legendre's formula.
            valuation = sum(r.bit_count() for r in counts) - (k - 1).bit_count() - 1
            result.append((sum(parts) + k, valuation, counts))
    return tuple(result)


@cache
def nonlinear_bounds(depths):
    # Absence of a term of length <= 8 means valuation > 7s.
    best = {}
    for l, valuation, counts in monomials(len(depths)):
        a = valuation + sum(r * d[0] for r, d in zip(counts, depths))
        b = sum(r * d[1] for r, d in zip(counts, depths))
        best[l] = lower_envelope(best[l], (a, b)) if l in best else (a, b)
    return best


@cache
def binary_coordinates(z, weights, generators):
    """Unit masks for consistency and for the coefficient of each generator."""
    size = len(generators)
    if len(basis(generators)) < size:
        return None
    encoded = basis((v << size) | (1 << i) for i, v in enumerate(generators))
    bits = {}
    for index, (i, j, _) in enumerate(ROWS):
        if i not in weights:
            continue
        word = remainder(1 << (size + index), encoded)
        values = trace_mask(z, i, j)
        while word:
            bit = word & -word
            bits[bit] = bits.get(bit, 0) ^ values
            word ^= bit
    possible = ALL_UNITS
    for bit, values in bits.items():
        if bit >= 1 << size:
            possible &= ~values
    return possible, tuple(bits.get(1 << j, 0) for j in range(size))


def layer_columns(D, bounds, mask, h, columns):
    vectors = [v & mask for v in directions(DEEP_DIRECTIONS)]
    slots = []
    for cluster, ((p, m), depths) in enumerate(zip(D, bounds)):
        nonlinear = nonlinear_bounds(tuple(depths))
        for l in range(1, 8 * m + 1):
            tail = nonlinear.get(l)
            if l <= m:
                v = (
                    depths[l - 1]
                    if tail is None
                    else lower_envelope(depths[l - 1], tail)
                )
            elif tail is not None:
                v = tail
            else:
                continue
            if above(v, h):
                continue
            if p[0] == 1:
                col = cusp_column(p, l, mask)
                if col is None:
                    continue
                scale, word = col
                if above((v[0] + scale, v[1]), h):
                    continue
                extra = (word,)
            else:
                assert p[0] == 2
                scale, extra = 0, tuple(v & mask for v in columns(p, l)[-2:])
            if l <= m and scale == 0:
                slots.append((cluster, l - 1, tail, len(vectors), len(extra)))
            vectors.extend(extra)
    return tuple(vectors), slots


def check_depth(D, z, s, slope, increments, columns):
    bounds = [[(s + e, slope) for e in inc] for inc in increments]
    levels = [(lower_power(i, s), i * slope) for i, _, _ in ROWS]
    cutoff = (7 * s, 7 * slope)
    candidates = set(levels) | {(a + 1, b) for a, b in levels}
    events = sorted(v for v in candidates if dominates(cutoff, v))
    possible = ALL_UNITS
    for h in events:
        # Use only coordinates whose bound is >= h throughout the depth interval.
        # A retained bound must be identically h or strictly greater everywhere.
        use = [v == h or above(v, h) for v in levels]
        mask = sum(1 << b for b, keep in enumerate(use) if keep)
        weights = frozenset(w[0] for w, v in zip(ROWS, levels) if v == h)
        vectors, slots = layer_columns(D, bounds, mask, h, columns)
        test = binary_coordinates(z, weights, vectors)
        if test is None:
            continue
        allowed, digits = test
        possible &= allowed
        if not possible:
            return
        for cluster, j, tail, start, length in slots:
            zero = all(not (d & possible) for d in digits[start : start + length])
            new = (h[0] + int(zero), h[1])
            if tail is not None:
                new = lower_envelope(new, tail)
            if dominates(new, bounds[cluster][j]):
                bounds[cluster][j] = new
    raise AssertionError((D, z, s, slope, possible.bit_count()))


def check_refined_padding(D, z, columns):
    jets = tuple(c for p, m in D for c in columns(p, m))
    for pair in (FIRST, DEEP_DIRECTIONS):
        cs = directions(pair) + jets
        assert len(basis(cs)) == len(cs)
    shallow = first_digits(D, z, True, columns)
    deep = first_digits(D, z, False, columns)
    for s in range(1, 12):
        check_depth(D, z, s, 0, shallow if s == 1 else deep, columns)
    check_depth(D, z, 12, 1, deep, columns)


def check_doubled_cubic(D, z, columns, offset, doubled):
    """Test the inhomogeneous logarithm after the cubic padding digit vanishes."""
    ((p, m),) = D
    assert p[0] == 3 and m == 2
    pad = tuple(columns(p, m))
    large = tuple(tangent(z, 1 << j) for j in range(11))
    first = directions(FIRST) + large
    assert len(basis(first + pad)) == len(basis(first)) + len(pad)
    base = doubled(offset(p))
    for s in (1, 2, 3):
        levels = [lower_power(i, s) for i, _, _ in ROWS]
        mask = sum(1 << j for j, h in enumerate(levels) if h >= 2)
        weights = frozenset(w[0] for w, h in zip(ROWS, levels) if h == 2)
        rows = tuple(r & mask for r in directions(DEEP_DIRECTIONS))
        assert len(basis(rows)) == len(rows)
        span = basis(rows + tuple(c & mask for c in pad))
        # The base offset belongs to the doubled reference divisor modulo eight.
        value = remainder(base & mask, span)
        possible = ALL_UNITS
        if s == 1:
            test = binary_coordinates(z, frozenset({1}), directions(FIRST) + pad)
            assert test is not None
            possible &= test[0]
        tests = {}
        for j, (i, k, _) in enumerate(ROWS):
            if i not in weights:
                continue
            residual = remainder(1 << j, span)
            while residual:
                bit = residual & -residual
                tests[bit] = tests.get(bit, 0) ^ trace_mask(z, i, k)
                residual ^= bit
        for j in range(len(ROWS)):
            bit = 1 << j
            covered = tests.get(bit, 0)
            possible &= covered if value & bit else ~covered
        assert not possible


def check_large_cusp(degree, divisors, columns, offset, doubled):
    assert 13 <= degree <= 17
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
                if not remainder(value, basis(tuple(cs) + directions(FIRST))):
                    assert degree == 17
                    check_doubled_cubic(D, root, columns, offset, doubled)
            elif degree >= 15:
                check_refined_padding(D, root, columns)
            else:
                check_standard_padding(D, root, columns)
            count += 3  # The three images of the large cusp under axis permutation.
    return count
