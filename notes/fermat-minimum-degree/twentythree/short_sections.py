"""Compute a first Abel–Jacobi digit from a principal divisor with small support."""

from functools import cache, reduce
from operator import xor

import sections
from mod_four import ring, trace_digit
from sections import field


@cache
def parameters(n):
    """Full-degree unit t-parameters, one per Frobenius orbit."""
    ff = field(n)
    return tuple(
        a
        for a in range(2, 1 << n)
        if min(orbit := {ff.power(a, 1 << k) for k in range(n)}) == a
        and len(orbit) == n
    )


@cache
def polynomial(n, a):
    ff = field(n)
    result = [1]
    for k in range(n):
        root = ff.power(a, 1 << k)
        result = [ff.product(c, root) ^ d for c, d in zip(result + [0], [0] + result)]
    assert set(result) <= {0, 1}
    return tuple(result)


@cache
def monomials(bound):
    """Distinct pole orders at infinity, using v^23 = t(1-t)^3."""
    return sorted(
        (23 * e + 4 * j - 23 * (3 * j // 23), j, e)
        for j in range(23)
        for e in range(bound // 23 + 1)
        if 23 * e + 4 * j - 23 * (3 * j // 23) <= bound
    )


@cache
def value(n, a, term):
    ff = field(n)
    _, j, e = term
    v = ff.power(ff.product(a, ff.power(1 ^ a, 3)), pow(23, -1, ff.order))
    return ff.product(
        ff.power(a, e), ff.product(ff.power(v, j), ff.power(1 ^ a, -(3 * j // 23)))
    )


@cache
def smaller_places(seed_degree):
    return tuple((d, t) for d in range(2, seed_degree + 1) for t in parameters(d))


@cache
def packed_values(seed_degree, term):
    """Place each value in a separate byte for simultaneous binary addition."""
    assert seed_degree <= 8
    return sum(
        value(d, t, term) << (8 * i)
        for i, (d, t) in enumerate(smaller_places(seed_degree))
    )


def support(target, seed_degree):
    """Find a simple principal divisor supported on the target and smaller places."""
    n, a = target
    smaller = smaller_places(seed_degree)
    terms = monomials(n + 21)
    pivots = {}
    kernel = []
    for i, term in enumerate(terms):
        word, rep = value(n, a, term), 1 << i
        while word.bit_length() in pivots:
            w, c = pivots[word.bit_length()]
            word ^= w
            rep ^= c
        if word:
            pivots[word.bit_length()] = word, rep
        else:
            kernel.append(rep)
    # Each new kernel vector is the highest set bit of every new relation.
    ones = sum(1 << (8 * i) for i in range(len(smaller)))
    low_bits, high_bits = 127 * ones, 128 * ones
    old = [(0, 0)]
    for gen in kernel:
        gen_values = reduce(
            xor,
            (
                packed_values(seed_degree, t)
                for i, t in enumerate(terms)
                if (gen >> i) & 1
            ),
        )
        new = [(m ^ gen, v ^ gen_values) for m, v in old]
        bound = terms[gen.bit_length() - 1][0]
        for mask, v in new:
            # A nonzero low seven-bit digit carries into bit seven on adding
            # 127. No byte can overflow into its neighbour.
            zeros = ~(((v & low_bits) + low_bits) | v) & high_bits
            points = [target]
            while zeros:
                bit = zeros & -zeros
                points.append(smaller[(bit.bit_length() - 1) // 8])
                zeros ^= bit
            if sum(d for d, t in points) == bound:
                chosen = tuple(t for i, t in enumerate(terms) if (mask >> i) & 1)
                return chosen, tuple(points)
        old.extend(new)
    return None


@cache
def chart_data(n, a):
    r = ring(n)
    t = r.canonical_root(a, polynomial(n, a))
    omt = r.add(r.one, r.neg(t))
    v = r.root23(r.mul(t, r.power(omt, 3)))
    return r, t, v, omt


@cache
def jet(n, a, term):
    r, t, v, omt = chart_data(n, a)
    _, j, e = term
    den = 3 * j // 23
    scalar = r.mul(r.power(t, e), r.mul(r.power(v, j), r.power(omt, -den)))
    # Logarithmic derivative in t, using 23 v'/v = 1/t - 3/(1-t).
    logarithmic = (r.ff.power(a, -1) if (e + j) % 2 else 0) ^ (
        r.ff.power(1 ^ a, -1) if (j + den) % 2 else 0
    )
    return scalar, r.ff.product(scalar[0], logarithmic)


def displacement(n, a, terms):
    """Trace of the displacement from Q(t)=0 to the simple zero of a section."""
    r = ring(n)
    value = (0, 0)
    slope = 0
    for term in terms:
        scalar, derivative = jet(n, a, term)
        value = r.add(value, scalar)
        slope ^= derivative
    assert value[0] == 0 and slope
    dt = r.ff.product(value[1], r.ff.power(slope, -1))
    return trace_digit(n, a, dt)


@cache
def base_offsets():
    """Recover all 21 digits in degrees two through six by principal divisors."""
    places = tuple((n, a) for n in range(2, 7) for a in parameters(n))
    terms = monomials(31)
    # Each mask selects terms in increasing order of pole degree.
    witnesses = (
        0x3,
        0x7,
        0xD,
        0x15,
        0xFD,
        0x36D,
        0x3C5,
        0x797,
        0xA43,
        0x24CD,
        0x1A381,
        0x1057D,
        0x36105,
        0x347CB,
        0x3C15D,
        0x54FA1,
        0x585A3,
        0x4AFBF,
        0x4A4D5,
        0x1EC277,
        0x1DC69B,
    )
    pivots = {}
    for mask in witnesses:
        assert 0 < mask < 1 << len(terms)
        chosen = tuple(t for j, t in enumerate(terms) if (mask >> j) & 1)
        zeros = [
            i
            for i, p in enumerate(places)
            if reduce(xor, (value(*p, t) for t in chosen)) == 0
        ]
        assert sum(places[i][0] for i in zeros) == chosen[-1][0]
        row = sum(1 << i for i in zeros)
        digit = reduce(xor, (displacement(*places[i], chosen) for i in zeros), 0)
        while row.bit_length() in pivots:
            prev_row, prev_digit = pivots[row.bit_length()]
            row ^= prev_row
            digit ^= prev_digit
        assert row
        pivots[row.bit_length()] = row, digit
    assert len(pivots) == len(places) == 21
    digits = {}
    for i, place in enumerate(places):
        row, digit = 1 << i, 0
        while row:
            prev_row, prev_digit = pivots[row.bit_length()]
            row ^= prev_row
            digit ^= prev_digit
        digits[place] = digit
    return digits


@cache
def first_offset(n, a):
    if n <= 6:
        return base_offsets()[n, a]
    relation = support((n, a), min(n - 1, 8))
    if relation is not None:
        terms, points = relation
        digit = 0
        for d, t in points:
            digit ^= displacement(d, t, terms)
            if (d, t) != (n, a):
                digit ^= first_offset(d, t)
        return digit
    return sections.canonical_offset(a, polynomial(n, a), 2001, 1)
