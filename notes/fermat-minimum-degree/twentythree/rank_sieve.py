"""Verify rational Mordell–Weil directions and symmetric-power disks for F_23."""

from collections import Counter
from functools import cache
import sys

from flint import fmpz_poly, nmod_poly
from sections import (
    WEIGHTS,
    JetRing,
    derivative,
    evaluate,
    field,
    graded_class,
    projections,
)
from quadratic import known_direction
from local17 import chart, PERMS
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
    pp = sum((places(n) for n in range(1, degree + 1)), ())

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
    n, xyz = P
    assert n >= 3
    r = JetRing(n, 4, 1)
    x = r.const(xyz[0])
    y = r.pow(r.neg(r.add(r.one, r.pow(x, 23))), pow(23, -1, r.exp))
    return sum(v << (11 * s) for s, v in enumerate(projections(r, (x, y, r.one), 2001)))


def control():
    X = fmpz_poly([0, 1])
    one = X**0
    f, rem = divmod((one + X) ** 23 - X**23 - one, 23 * X * (1 + X) * (1 + X + X**2))
    assert rem == 0 and f.degree() == 18
    co = list(map(int, f.coeffs()))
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
    assert 1 <= degree <= 10
    counts = Counter()
    for D in divisors(degree):
        cols = [c for p, m in D for c in columns(p, m)]
        assert len(cols) == degree
        unusual = [(p, m) for p, m in D if p[0] > 2]
        if not unusual:
            # Subtract the exact rational lift supported on cusps and T0.
            assert all(quotient_test(cols, 0, plane)[1] for plane in (first, deep)), D
            counts["isolated reference"] += 1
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
        assert not quotient_test(cols, value, deep)[0], D
        counts["excluded modulo eight"] += 1
    assert sum(counts.values()) == (1 << (degree + 1)) - 1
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
    check([int(d) for d in sys.argv[1:]] or [6, 7, 8])
