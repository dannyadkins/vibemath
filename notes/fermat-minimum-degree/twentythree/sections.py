"""Square-zero Abel–Jacobi computation on v^23 = t(1-t)^3 at an unramified place."""

from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "nineteen" / "minimum"))
from hermitian import JetRing
from local17 import field, PERMS
from flint import nmod_poly

WEIGHTS = tuple(
    (i, j, 23 - i - j)
    for i in range(1, 22)
    for j in range(1, 23 - i)
    if j == 3 * i % 23
)


def evaluate(ring, polynomial, t):
    value = ring.zero
    for c in reversed(polynomial):
        constant = (nmod_poly([c % ring.m], ring.m),) + ring.zero[1:]
        value = ring.add(ring.mul(value, t), constant)
    return value


def derivative(polynomial):
    return tuple(i * c for i, c in enumerate(polynomial) if i)


def local(residue, polynomial, length, modulus):
    """Expand the Riemann–Roch generators in U=Q(t) at the given root of Q mod 2."""
    n = len(polynomial) - 1
    r = JetRing(n, modulus, length)
    t = r.const(residue)
    u = r.t if length > 1 else r.zero
    for _ in range(length.bit_length() + 6):
        error = r.sub(evaluate(r, polynomial, t), u)
        if error == r.zero:
            break
        dt = evaluate(r, derivative(polynomial), t)
        assert r.at(dt, 0)
        t = r.sub(t, r.mul(error, r.pow(dt, r.exp - 1)))
    assert evaluate(r, polynomial, t) == u
    omt = r.sub(r.one, t)
    rhs = r.mul(t, r.pow(omt, 3))
    v = r.pow(rhs, pow(23, -1, r.exp))
    assert r.pow(v, 23) == rhs
    inv = r.pow(omt, r.exp - 1)
    vs = [r.one]
    for _ in range(1, 23):
        vs.append(r.mul(vs[-1], v))
    ts = [r.pow(t, e) for e in range(n)]
    den = [r.one, inv, r.pow(inv, 2)]
    generators = {
        (j, e): r.mul(r.mul(vs[j], den[3 * j // 23]), ts[e])
        for j in range(23)
        for e in range(n)
    }
    return r, t, generators


@cache
def section(residue, polynomial, order):
    """Find and check a section with reduction vanishing to exactly this order."""
    n = len(polynomial) - 1
    r, _, generators = local(residue, polynomial, order, 2)
    terms = [
        (j, e, i)
        for j, e in generators
        for i in range(
            1 + (n * order - 4 * j + 23 * (3 * j // 23) - 23 * e) // (23 * n)
        )
    ]
    mask = (1 << (n * order)) - 1
    packed = {
        ix: sum(r.at(v, d) << (n * d) for d in range(order))
        for ix, v in generators.items()
    }
    pivots = {}
    kernel = []
    for index, (j, e, i) in enumerate(terms):
        col = (packed[j, e] << (n * i)) & mask
        rep = 1 << index
        while col and col.bit_length() in pivots:
            a, b = pivots[col.bit_length()]
            col ^= a
            rep ^= b
        if col:
            pivots[col.bit_length()] = col, rep
        else:
            kernel.append(rep)
    assert len(kernel) == 1, (residue, order, len(kernel))
    return [term for i, term in enumerate(terms) if (kernel[0] >> i) & 1]


@cache
def canonical_offset(residue, polynomial, order, level):
    """Return the graded class at the canonical lift Q(t)=0, using Serre duality."""
    n = len(polynomial) - 1
    ff = field(n)
    scale = 2 ** (level - 1)
    length, modulus = order * scale, 4 * scale
    terms = section(residue, polynomial, order)
    r, t, generators = local(residue, polynomial, 2 * length, modulus)
    group = {}
    for j, e, i in terms:
        group.setdefault((j, e), []).append(i)
    g = r.zero
    for ix, indices in group.items():
        co = [0] * (max(indices) + 1)
        for i in indices:
            co[i] = 1
        p = nmod_poly(co, modulus)
        g = r.add(g, tuple(p.mul_low(v, 2 * length) for v in generators[ix]))
    g = r.pow(g, scale)
    assert all(int(a) % (2 * scale) == 0 for part in g for a in part.coeffs()[:length])
    rr = JetRing(n, 2, length)
    unit = rr.convert(g, length, 1)
    assert rr.at(unit, 0)
    polar = rr.mul(rr.convert(g, 0, 2 * scale), rr.pow(unit, rr.exp - 1))
    t = rr.convert(t, 0, 1)
    x = rr.pow(t, pow(23, -1, rr.exp))
    y = rr.pow(rr.sub(t, rr.one), pow(23, -1, rr.exp))
    jac = rr.pow(evaluate(rr, derivative(polynomial), t), rr.exp - 1)
    offset = 0
    for k, (i, j, _) in enumerate(WEIGHTS):
        form = rr.mul(
            jac, rr.mul(rr.pow(x, (i - 23) % rr.exp), rr.pow(y, (j - 23) % rr.exp))
        )
        offset |= ff.traces[rr.at(rr.mul(polar, form), length - 1)] << k
    return offset


def graded_class(r, t, order, level):
    """Class of the unramified orbit above t; the 23rd-power map is bijective here."""
    assert r.m == 4 and r.L == 1 and level in (1, 2)
    ff = field(r.n)
    a = r.at(t, 0)
    orbit = {ff.power(a, 1 << j) for j in range(r.n)}
    assert len(orbit) == r.n
    co = [1]
    for root in sorted(orbit):
        co = [ff.product(c, root) ^ d for c, d in zip(co + [0], [0] + co)]
    assert set(co) <= {0, 1}
    Q = tuple(co)
    w = canonical_offset(min(orbit), Q, order, level)
    d = evaluate(r, Q, t)
    assert all(int(v[0]) % 2 == 0 for v in d)
    digit = sum((int(v[0]) // 2) << b for b, v in enumerate(d))
    # Doubling a point in the first kernel gives a class modulo eight.
    # Its displacement uses both the constant and linear differential coefficients.
    rr, t_series, _ = local(a, Q, level, 2)
    xx = rr.pow(t_series, pow(23, -1, rr.exp))
    yy = rr.pow(rr.sub(t_series, rr.one), pow(23, -1, rr.exp))
    qprime = evaluate(rr, derivative(Q), t_series)
    assert rr.at(qprime, 0)
    jac = rr.pow(qprime, rr.exp - 1)
    for col, (ii, jj, _) in enumerate(WEIGHTS):
        form = rr.mul(
            jac,
            rr.mul(rr.pow(xx, (ii - 23) % rr.exp), rr.pow(yy, (jj - 23) % rr.exp)),
        )
        change = ff.product(digit, rr.at(form, 0))
        if level == 2:
            change ^= ff.product(ff.power(digit, 2), rr.at(form, 1))
        w ^= ff.traces[change] << col
    return w


def projections(r, xyz, order, level=1):
    """Apply the six permuted quotient maps to an unramified Fermat orbit."""
    rows = []
    for i, _, k in PERMS:
        den = r.pow(xyz[k], r.exp - 1)
        x = r.mul(xyz[i], den)
        rows.append(graded_class(r, r.neg(r.pow(x, 23)), order, level))
    return rows
