"""Binary descent on the hyperelliptic quotient of a Fermat curve at 29 or 31."""

import argparse
from collections import Counter
from functools import cache
from itertools import permutations
import json
from pathlib import Path
import sys

from flint import fmpz_mat, fmpz_poly, nmod_poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "nineteen" / "minimum"))
from hermitian import JetRing, chart, field
from verify17 import basis, remainder

P = 29
G = (P - 1) // 2


def shifted(coefficients, k):
    """Multiply by lambda^k in (Z/8)[lambda]/(lambda^P-2)."""
    return [
        (coefficients[(i - k) % P] << ((k + (i - k) % P) // P)) % 8 for i in range(P)
    ]


def unit_class(coefficients):
    a = [0] * P
    for j, c in enumerate(coefficients):
        a[j % P] = (a[j % P] + (int(c) << (j // P))) % 8
    assert a[0] % 2 == 1
    mask = 0
    for i in range(1, 2 * P + 1):
        if ((a[i % P] - (i % P == 0)) >> (i // P)) & 1:
            record = i % 2 or i == 2 * P
            if record:
                mask |= 1 << i
            k, repeats = (i, 1) if record else (i // 2, 2)
            for _ in range(repeats):
                a = [(x + y) % 8 for x, y in zip(a, shifted(a, k))]
    assert a[0] % 8 == 1 and all(x % 4 == 0 for x in a[1:])
    return mask


def log_digit(local_class):
    allowed = sum(1 << (P + 2 * j) for j in range(1, G + 1))
    assert local_class & ~allowed == 0
    v = 0
    for j in range(1, G + 1):
        if (local_class >> (P + 2 * j)) & 1:
            v ^= 1 << (j - 1)
            if 2 * j <= G:
                v ^= 1 << (2 * j - 1)
    return v


def selmer_line():
    units = json.loads(
        (
            HERE / ("positive_units.json" if P == 29 else "positive_units_31.json")
        ).read_text()
    )
    f = fmpz_poly([-2] + [0] * (P - 1) + [1])
    assert all(f.resultant(fmpz_poly(u)) == 1 for u in units)
    rows = basis(unit_class(u) for u in units)
    assert len(rows) == G
    local = []
    for j in range(1, G + 1):
        a = [1] + [0] * (2 * j - 1) + [-2 * (-1) ** j]
        v = unit_class(a)
        assert v == 1 << (P + 2 * j)
        local.append(v)
    assert len(basis(list(rows.values()) + local)) == 2 * G - 1
    indices = (2, 3, 4, 5, 6, 7, 8, 12) if P == 29 else (2, 3, 12, 13, 14, 15)
    witness = sum(1 << (P + 2 * j) for j in indices)
    assert not remainder(witness, rows)
    return log_digit(witness)


@cache
def places(n):
    if n == 1:
        return tuple((1, pt) for pt in ((0, 1, 1), (1, 0, 1), (1, 1, 0)))
    f = field(n)
    inverse = pow(P, -1, f.order)
    result = []
    for x in range(2, 1 << n):
        orbit = {f.power(x, 1 << j) for j in range(n)}
        if len(orbit) == n and min(orbit) == x:
            y = f.power(1 ^ f.power(x, P), inverse)
            result.append((n, (x, y, 1)))
    return tuple(result)


def divisors(d):
    pp = sum((places(i) for i in range(1, d + 1)), ())

    def visit(left, start):
        if not left:
            yield ()
        for i in range(start, len(pp)):
            n, _ = pp[i]
            if n > left:
                break
            for m in range(1, left // n + 1):
                for tail in visit(left - n * m, i + 1):
                    yield ((pp[i], m),) + tail

    return visit(d, 0)


@cache
def offset(point, displacement=0):
    n, xyz = point
    if n <= 2:
        assert displacement == 0
        return 0
    ring = JetRing(n, 8, 1)
    delta = ring.const(displacement)
    x = ring.add(ring.const(xyz[0]), delta, delta)
    y = ring.pow(ring.neg(ring.add(ring.one, ring.pow(x, P))), pow(P, -1, ring.exp))
    assert ring.at(y, 0) == xyz[1]
    coords = [x, y, ring.one]
    out = 0
    for k in range(3):
        t = ring.neg(
            ring.mul(
                ring.mul(coords[(k + 1) % 3], coords[(k + 2) % 3]),
                ring.pow(coords[k], (-2) % ring.exp),
            )
        )
        cols = [ring.mul(t, ring.const(1 << i)) for i in range(n)]
        M = fmpz_mat([[int(col[j][0]) for col in cols] for j in range(n)])
        poly = M.charpoly()
        # det(1 + lambda² M) from the characteristic polynomial of M.
        coefficients = [0] * (2 * n + 1)
        for j in range(n + 1):
            coefficients[2 * j] = (-1) ** j * int(poly[n - j])
        out |= log_digit(unit_class(coefficients)) << (G * k)
    return out


@cache
def columns(point, m, shallow):
    n, xyz = point
    a, b, _ = chart(xyz)
    f = field(n)
    r = JetRing(n, 2, (2 if shallow else 1) * m)
    x = r.add(r.const(xyz[a]), r.t) if r.L > 1 else r.const(xyz[a])
    y = r.pow(r.add(r.one, r.pow(x, P)), pow(P, -1, r.exp))
    assert r.at(y, 0) == xyz[b]
    cols = [0] * (n * m)
    for k in range(3):
        for i in range(1, G + 1):
            w = [i, i, i]
            w[k] = P - 2 * i
            form = r.mul(r.pow(x, w[a] - 1), r.pow(y, (w[b] - P) % r.exp))
            for j in range(1, m + 1):
                for h in range(n):
                    u = 1 << h
                    d = f.product(r.at(form, j - 1), u)
                    if shallow:
                        d ^= f.product(r.at(form, 2 * j - 1), f.power(u, 2))
                    cols[n * (j - 1) + h] |= f.traces[d] << (G * k + i - 1)
    return tuple(cols)


def controls():
    assert pow(2, P - 1, P * P) != 1
    if P == 29:
        # Regularity, the four differential spaces of the S3 quotient, and
        # the rational point count from the rank bound and good prime seven.
        from fractions import Fraction
        from math import comb

        bernoulli = [Fraction(1)]
        for n in range(1, P - 2):
            bernoulli.append(
                -sum(comb(n + 1, j) * v for j, v in enumerate(bernoulli)) / (n + 1)
            )
        assert all(bernoulli[j].numerator % P for j in range(2, P - 1, 2))
        weights = {
            (a, b, P - a - b)
            for a in range(1, P)
            for b in range(a + 1, P - a)
            if b < P - a - b
        }
        representatives = [(1, 2, 26), (1, 3, 25), (1, 4, 24), (1, 8, 20)]
        for triple in representatives:
            orbit = {tuple(sorted(r * a % P for a in triple)) for r in range(1, P)}
            regular_forms = {t for t in orbit if sum(t) == P}
            assert len(regular_forms) == 14 and regular_forms <= weights
            weights -= regular_forms
        assert not weights
        assert all(pow(7, n, P) != 1 for n in (1, 2, 3))
        rank_bound = len(representatives) * ((P - 5) // 4)
        assert 8 + 2 * rank_bound + (2 * rank_bound) // 5 == 65

        # On the cubic disks the six conjugate residue points form a single
        # free permutation orbit. The invariant has a simple zero on each.
        f = field(3)
        xyz = places(3)[0][1]
        ordered = {
            (f.product(x, f.power(z, -1)), f.product(y, f.power(z, -1)), 1)
            for x, y, z in permutations(xyz)
        }
        residues = {
            tuple(f.power(c, 2**j) for c in point)
            for _, point in places(3)
            for j in range(3)
        }
        assert ordered == residues and len(ordered) == 6
        for x, y, _ in ordered:
            s3 = f.product(x, y)
            s2 = s3 ^ x ^ y
            y_prime = f.power(f.product(x, f.power(y, -1)), P - 1)
            assert y_prime == 1 and x ^ y == 1
            assert s3 and f.power(s2, 3) == f.power(s3, 2)
        # Leading coefficients of the rational quotient equation in C.
        # For C^9 and C^8 the power-sum formula gives polynomials in B.
        from math import factorial

        expected = {9: [145, -29], 8: [2871, -4785, 1305]}
        for k, co in expected.items():
            for j, value in enumerate(co):
                i = P - 3 * k - 2 * j
                assert i >= 0
                assert P * (-1) ** j * factorial(i + j + k - 1) == value * factorial(
                    i
                ) * factorial(j) * factorial(k)
    # An actual global point giving the upper bound, checked over two residue fields.
    x = fmpz_poly([0, 1])
    r, rem = divmod(
        (1 + x) ** P - x**P - 1,
        P * x * (1 + x) * (1 + x + x * x) ** (1 if P == 29 else 2),
    )
    assert rem == 0 and r.degree() == 24
    checks = (
        ((3, 3, (1,)), (7, 8, (4,)), (29, 8, (4,)))
        if P == 29
        else ((3, 8, (4,)), (23, 12, (4, 6)))
    )
    for q, degree, subdegrees in checks:
        X = nmod_poly([0, 1], q)
        f = nmod_poly(list(map(int, r.coeffs())), q)
        assert pow(X, q**degree, f) == X
        for subdegree in subdegrees:
            assert (pow(X, q**subdegree, f) - X).gcd(f).degree() == 0
    # Independent finite norms for perturbed lifts verify the local
    # Kummer-to-log conversion, trace, and Cartier term together.
    for n in range(3, 6 if P == 29 else 5):
        for point in places(n):
            for h, col in enumerate(columns(point, 1, True)):
                assert offset(point, 1 << h) ^ offset(point) == col


def orbit_fibers():
    # The five degree-six nonstandard or nonisolated residue configurations
    # include the three full S3-orbit divisors listed here.
    return (
        {pt: 2 for pt in places(1)},
        {places(2)[0]: 3},
        {pt: 1 for pt in places(3)},
    )


def contains_padded_fiber(D, fibers):
    multiplicities = dict(D)
    for fiber in fibers:
        if any(multiplicities.get(pt, 0) < m for pt, m in fiber.items()):
            continue
        if all(pt[0] <= 2 or m == fiber.get(pt, 0) for pt, m in D):
            return True
    return False


def check(d, W):
    planes = [W << (G * k) for k in range(3)]
    fibers = orbit_fibers()
    counts = Counter()
    survivors = []
    for D in divisors(d):
        unusual = [(pt, m) for pt, m in D if pt[0] > 2]
        target = 0
        for pt, m in unusual:
            if m % 2:
                target ^= offset(pt)
        shallow = sum((columns(pt, m, True) for pt, m in D), ())
        B = basis(planes + list(shallow))
        if remainder(target, B):
            counts["excluded at first digit"] += 1
            continue
        deep = sum((columns(pt, m, False) for pt, m in D), ())
        H = basis(planes + list(deep))
        k1, k2 = d + 3 - len(B), d + 3 - len(H)
        if not unusual and (k1, k2) == (0, 0):
            counts["isolated reference"] += 1
            continue
        if unusual and not k1 and all(m % 2 == 0 for pt, m in unusual):
            doubled = 0
            for pt, m in unusual:
                if (m // 2) % 2:
                    doubled ^= offset(pt)
            if remainder(doubled, H):
                counts["excluded at second digit"] += 1
                continue
        if (k1, k2) == (1, 1) and contains_padded_fiber(D, fibers):
            counts["S3 fiber with standard padding"] += 1
            continue
        survivors.append(D)
    counts["unresolved"] = len(survivors)
    assert sum(counts.values()) == (1 << (d + 1)) - 1
    print(d, dict(counts), flush=True)
    return survivors


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, choices=(29, 31), default=29)
    parser.add_argument("degrees", type=int, nargs="*")
    args = parser.parse_args()
    P = args.prime
    G = (P - 1) // 2
    W = selmer_line()
    assert W == (8790 if P == 29 else 30766)
    controls()
    for d in args.degrees or range(2, 12 if P == 29 else 5):
        if not 1 <= d <= (17 if P == 29 else 4):
            parser.error(
                "supported degrees are 1–17 for exponent 29 and 1–4 for exponent 31"
            )
        out = check(d, W)
        if d <= 11:
            assert not out
        if out:
            print("First unresolved disks:", out[:4], flush=True)
