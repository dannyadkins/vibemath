"""Verify rational Mordell–Weil directions and symmetric-power disks for F_23."""

import sys
from collections import Counter
from functools import cache

from cusp_orbits import check_cusp_orbits, check_padded_cusp_orbits
from flint import fmpz_poly, nmod_poly
from local17 import PERMS, chart
from mod_four import projected_offset
from quadratic import known_direction
from refined_moments import check_large_cusp
from sections import (
    WEIGHTS,
    JetRing,
    derivative,
    evaluate,
    field,
    graded_class,
)
from short_sections import first_offset, polynomial
from special_disks import check_missing_jet
from verify17 import basis, remainder


def quintic_direction():
    """Lift a root of the exact integral quintic section in the unramified ring."""
    q = (1, -1, -1, 1, 0, 1)
    qbar = nmod_poly(list(q), 2)
    assert qbar.factor() == (1, [(qbar, 1)])
    r = JetRing(5, 4, 1)
    v = next(
        r.const(a) for a in range(2, 32) if not r.at(evaluate(r, q, r.const(a)), 0)
    )
    slope = evaluate(r, derivative(q), v)
    assert r.at(slope, 0)
    v = r.sub(v, r.mul(evaluate(r, q, v), r.pow(slope, r.exp - 1)))
    assert evaluate(r, q, v) == r.zero
    inv = r.pow(v, r.exp - 1)
    u = r.sub(v, inv)
    t = r.mul(r.pow(u, 3), inv)
    assert r.pow(v, 23) == r.mul(t, r.pow(r.sub(r.one, t), 3))
    return tuple(graded_class(r, t, 2001, level) for level in (1, 2))


@cache
def places(n):
    if n == 1:
        return tuple((1, p) for p in ((0, 1, 1), (1, 0, 1), (1, 1, 0)))
    ff = field(n)
    out = []
    for x in range(2, 1 << n):
        orbit = {ff.power(x, 1 << j) for j in range(n)}
        if min(orbit) == x and len(orbit) == n:
            y = ff.power(1 ^ ff.power(x, 23), pow(23, -1, ff.order))
            out.append((n, (x, y, 1)))
    return tuple(out)


def divisors(degree):
    # The six degree-eleven cusp places are tested separately by their exact
    # logarithm expansions, including rational cusp padding in degree twelve.
    assert 1 <= degree <= 17
    pp = sum((places(n) for n in range(1, degree + 1) if n != 11), ())

    def visit(left, start):
        if left == 0:
            yield ()
        for b in range(start, len(pp)):
            n = pp[b][0]
            if n > left:
                break
            for m in range(1, left // n + 1):
                for rest in visit(left - n * m, b + 1):
                    yield ((pp[b], m),) + rest

    return visit(degree, 0)


@cache
def columns(P, m):
    n, xyz = P
    r = JetRing(n, 2, m)
    ff = field(n)
    a, b, _ = chart(xyz)
    if m == 1:
        out = [0] * n
        for s, perm in enumerate(PERMS):
            for i, w in enumerate(WEIGHTS):
                form = ff.product(
                    ff.power(xyz[a], w[perm.index(a)] - 1),
                    ff.power(xyz[b], w[perm.index(b)] - 23),
                )
                for h in range(n):
                    out[h] |= ff.traces[ff.product(form, 1 << h)] << (11 * s + i)
        return out
    x = r.const(xyz[a])
    if m > 1:
        x = r.add(x, r.t)
    y = r.pow(r.add(r.one, r.pow(x, 23)), pow(23, -1, r.exp))
    assert r.at(y, 0) == xyz[b]
    out = [0] * (n * m)
    for s, perm in enumerate(PERMS):
        for i, w in enumerate(WEIGHTS):
            form = r.mul(
                r.pow(x, w[perm.index(a)] - 1),
                r.pow(y, (w[perm.index(b)] - 23) % r.exp),
            )
            for j in range(m):
                for h in range(n):
                    u = 1 << h
                    action = ff.product(r.at(form, j), u)
                    out[n * j + h] |= ff.traces[action] << (11 * s + i)
    return out


@cache
def offset(P):
    """Six first-kernel classes at a nonstandard unramified reference lift."""
    assert P[0] >= 3
    return projected_offset(P, first_offset, polynomial)


def control():
    X = fmpz_poly([0, 1])
    one = X**0
    f, rem = divmod((one + X) ** 23 - X**23 - one, 23 * X * (1 + X) * (1 + X + X**2))
    assert rem == 0 and f.degree() == 18
    co = list(map(int, f.coeffs()))
    # Independent certificate of the exact degree of this non-torsion point.
    # All factors have degree six modulo 3 and degree nine modulo 23.
    for q, d, proper in ((3, 6, (2, 3)), (23, 9, (3,))):
        t = nmod_poly([0, 1], q)
        reduction = nmod_poly(co, q)
        assert pow(t, q**d, reduction) == t
        for k in proper:
            assert (pow(t, q**k, reduction) - t).gcd(reduction).degree() == 0
    value = 0
    degree = 0
    for n in (3, 4):
        r = JetRing(n, 4, 1)
        for p in places(n):
            x = r.const(p[1][0])
            delta = evaluate(r, co, x)
            assert r.at(delta, 0) == 0
            df = evaluate(r, derivative(co), x)
            assert r.at(df, 0)
            dx = r.mul(delta, r.pow(df, r.exp - 1))
            assert evaluate(r, co, r.sub(x, dx)) == r.zero
            v = offset(p)
            for b, col in enumerate(columns(p, 1)):
                if (int(dx[b][0]) // 2) % 2:
                    v ^= col
            value ^= v
            degree += n
    assert degree == 18 and value == sum(1399 << (11 * j) for j in range(6))


def doubled_row(z):
    """First kernel mod four to second kernel mod eight, by Cartier duality."""
    out = z
    for j, w in enumerate(WEIGHTS):
        image = tuple(12 * e % 23 for e in w)
        if sum(image) == 23:
            out ^= ((z >> WEIGHTS.index(image)) & 1) << j
    return out


def doubled(value):
    return sum(doubled_row((value >> (11 * s)) & 2047) << (11 * s) for s in range(6))


def quotient_test(cols, value, plane):
    """Return consistency and column independence after quotienting each row."""
    pivots = basis(remainder(c, plane) for c in cols)
    return remainder(remainder(value, plane), pivots) == 0, len(pivots) == len(cols)


def check_degree(degree, first, deep):
    assert 1 <= degree <= 17
    counts = Counter()
    for D in divisors(degree):
        cols = [c for p, m in D for c in columns(p, m)]
        assert len(cols) == degree
        unusual = [(p, m) for p, m in D if p[0] > 2]
        if not unusual:
            # Subtract the exact rational lift supported on cusps and T0.
            if all(quotient_test(cols, 0, plane)[1] for plane in (first, deep)):
                counts["isolated reference"] += 1
            else:
                check_missing_jet(D, columns)
                counts["isolated by second-order obstruction"] += 1
            continue
        value = 0
        for p, m in unusual:
            if m % 2:
                value ^= offset(p)
        consistent, independent = quotient_test(cols, value, first)
        if not consistent:
            counts["excluded modulo four"] += 1
            continue
        # The unique allowed digit is zero. Each remaining nonstandard
        # cluster is even, so its base modulo eight is a sum of doubled classes.
        assert independent and all(m % 2 == 0 for _, m in unusual), D
        value = 0
        for p, m in unusual:
            if (m // 2) % 2:
                value ^= doubled(offset(p))
        consistent, independent = quotient_test(cols, value, deep)
        if not consistent:
            counts["excluded modulo eight"] += 1
            continue
        # For fourfold clusters the second digit is also forced to zero.
        # Doubling in the second kernel preserves its digit in the third.
        assert independent and all(m % 4 == 0 for _, m in unusual), D
        value = 0
        for p, m in unusual:
            if (m // 4) % 2:
                value ^= doubled(offset(p))
        assert not quotient_test(cols, value, deep)[0], D
        counts["excluded modulo sixteen"] += 1
    if degree == 11:
        check_cusp_orbits()
        counts["isolated nonrational cusp orbit"] = 6
    if degree == 12:
        check_cusp_orbits()
        check_padded_cusp_orbits()
        counts["excluded degree-eleven cusp with padding"] = 18
    if degree >= 13:
        counts["excluded degree-eleven cusp with padding"] = check_large_cusp(
            degree, divisors, columns, offset, doubled
        )
    correction = 180 * ((1 << (degree - 10)) - 1) if degree >= 11 else 0
    expected = (1 << (degree + 1)) - 1 - correction
    assert sum(counts.values()) == expected
    print(f"Degree {degree}: {dict(counts)}.", flush=True)


def check_reduction_counts():
    """Count the first extension on which raising to the 23rd power has a kernel."""
    x = nmod_poly([0, 1], 2)
    assert pow(2, 11, 23) == 1 and all(pow(2, n, 23) != 1 for n in range(1, 11))
    assert (x**89 + 1).gcd((x + 1) ** 89 + 1).degree() == 0
    torus_parameters = ((x * (x + 1) ** 3) ** 89 + 1).gcd(x**2048 + x).degree()
    assert torus_parameters == 66
    assert 2049 + (3 + 23 * torus_parameters - 2049) // 11 == 2001


def check(degrees):
    check_reduction_counts()
    assert known_direction() == 1789
    assert quintic_direction() == (1071, 1797)
    first, deep = (1399, 1071), (1789, 1797)
    assert tuple(map(doubled_row, first)) == deep
    assert len(basis(first)) == len(basis(deep)) == 2
    planes = [
        basis(v << (11 * i) for i in range(6) for v in pair) for pair in (first, deep)
    ]
    control()
    print(
        "Both Mordell–Weil directions and the positive degree-18 control passed.",
        flush=True,
    )
    for d in degrees:
        check_degree(d, *planes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    check(
        [int(d) for d in sys.argv[1:]] or [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
    )
