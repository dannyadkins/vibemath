"""Binary descent on the hyperelliptic quotient of a Fermat curve at 29 or 31."""

import argparse
from collections import Counter
from functools import cache
from itertools import permutations
import json
from math import comb
from pathlib import Path
import sys

from flint import fmpz_mat, fmpz_poly, nmod_poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "nineteen" / "minimum"))
from hermitian import JetRing, MODULI, chart, field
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
    if P == 31 and n in (5, 10):
        roots = {}
        for x in range(f.order + 1):
            roots.setdefault(f.power(x, P), []).append(x)
        points = {
            (x, y, 1)
            for x in range(f.order + 1)
            for y in roots.get(1 ^ f.power(x, P), [])
        }
        points.update((x, 1, 0) for x in roots[1])
        result = []
        while points:
            point = next(iter(points))
            orbit = {tuple(f.power(c, 2**j) for c in point) for j in range(n)}
            points.difference_update(orbit)
            if len(orbit) == n:
                result.append((n, min(orbit)))
        return tuple(sorted(result))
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
def offset(point, displacement=0, *, modulus_bits=None):
    n, xyz = point
    if n <= 2 or (P == 31 and n in (5, 10)):
        assert displacement == 0
        return 0
    # Work in the unramified ring modulo 8 in its polynomial basis.
    variable = nmod_poly([0, 1], 8)
    if modulus_bits is None:
        modulus_bits = MODULI[n]
    modulus = nmod_poly([(modulus_bits >> i) & 1 for i in range(n + 1)], 8)
    x = nmod_poly(
        [((xyz[0] >> i) & 1) + 2 * ((displacement >> i) & 1) for i in range(n)], 8
    )
    exponent = 8 * ((1 << n) - 1)
    y = pow(-1 - pow(x, P, modulus), pow(P, -1, exponent), modulus)
    assert sum((int(y[i]) % 2) << i for i in range(n)) == xyz[1]
    coords = [x, y, nmod_poly([1], 8)]
    out = 0
    for k in range(3):
        t = (
            -(
                coords[(k + 1) % 3]
                * coords[(k + 2) % 3]
                * pow(coords[k], exponent - 2, modulus)
            )
            % modulus
        )
        column = t
        cols = []
        for _ in range(n):
            cols.append([int(column[j]) for j in range(n)])
            column = (column * variable) % modulus
        M = fmpz_mat(cols).transpose()
        poly = M.charpoly()
        # det(1 + lambda² M) from the characteristic polynomial of M.
        coefficients = [0] * (2 * n + 1)
        for j in range(n + 1):
            coefficients[2 * j] = (-1) ** j * int(poly[n - j])
        out |= log_digit(unit_class(coefficients)) << (G * k)
    return out


@cache
def simple_columns(point, shallow, *, residue_field=None):
    """Constant and linear coefficients of a pullback at a single point."""
    n, xyz = point
    a, b, _ = chart(xyz)
    f = field(n) if residue_field is None else residue_field
    trace = f.traces.__getitem__ if residue_field is None else f.trace
    x, y = xyz[a], xyz[b]
    y_prime = f.power(f.product(x, f.power(y, -1)), P - 1)
    cols = [0] * n
    for k in range(3):
        for i in range(1, G + 1):
            ex = (P - 2 * i if a == k else i) - 1
            ey = (P - 2 * i if b == k else i) - P
            constant = f.product(f.power(x, ex), f.power(y, ey))
            value = constant
            if shallow:
                slope = f.product(f.power(x, ex - 1), f.power(y, ey)) if ex % 2 else 0
                if ey % 2:
                    slope ^= f.product(f.product(constant, f.power(y, -1)), y_prime)
                value ^= f.power(slope, 1 << (n - 1))
            for h in range(n):
                cols[h] |= trace(f.product(1 << h, value)) << (k * G + i - 1)
    return tuple(cols)


@cache
def columns(point, m, shallow):
    if m == 1:
        return simple_columns(point, shallow)
    n, xyz = point
    a, b, _ = chart(xyz)
    f = field(n)
    r = JetRing(n, 2, (2 if shallow else 1) * m)
    x = r.add(r.const(xyz[a]), r.t) if r.L > 1 else r.const(xyz[a])
    # Lift the chosen residue root on the principal units. This also works
    # when the residue field contains nontrivial P-th roots of unity.
    rhs = r.add(r.one, r.pow(x, P))
    constant = r.at(rhs, 0)
    principal = r.mul(rhs, r.const(f.power(constant, -1)))
    exponent = 1 << r.L.bit_length()
    y = r.mul(r.const(xyz[b]), r.pow(principal, pow(P, -1, exponent)))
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


@cache
def permutation_orbit(place):
    """Frobenius places in a permutation orbit and the geometric stabilizer."""
    n, xyz = place
    f = field(n)
    points = set()
    for ordered in permutations(xyz):
        pivot = next(value for value in reversed(ordered) if value)
        points.add(tuple(f.product(value, f.power(pivot, -1)) for value in ordered))
    conjugacy_classes = frozenset(
        (n, min(tuple(f.power(c, 2**j) for c in pt) for j in range(n))) for pt in points
    )
    return conjugacy_classes, 6 // len(points)


def remove_permutation_fibers(divisor):
    padding = dict(divisor)
    used = set()
    dimension = 0
    for place, _ in divisor:
        if place in used:
            continue
        orbit, stabilizer = permutation_orbit(place)
        used.update(orbit)
        copies = min(padding.get(pt, 0) for pt in orbit) // stabilizer
        if copies:
            for pt in orbit:
                padding[pt] -= copies * stabilizer
            degree = len(orbit) * place[0] * copies * stabilizer
            assert degree % 6 == 0
            dimension += degree // 6
    return dimension, [(pt, m) for pt, m in padding.items() if m]


def next_padding_digit(unusual):
    """First possibly nonzero log digit of a multiply occurring reference."""
    power = min(m & -m for _, m in unusual)
    digit = 0
    for pt, m in unusual:
        if (m // power) % 2:
            digit ^= offset(pt)
    return power, digit


@cache
def effective_count(degree):
    if degree == 0:
        return 1

    def point_count(n):
        if P == 31 and n == 5:
            return 3 * 31
        if P == 31 and n == 10:
            return 3 * 31 + 2 * 31**2
        return 2**n + 1

    total = sum(
        point_count(n) * effective_count(degree - n) for n in range(1, degree + 1)
    )
    assert total % degree == 0
    return total // degree


def conjugacy(n, t, v):
    f = field(n)
    return (n, *min((f.power(t, 2**j), f.power(v, 2**j)) for j in range(n)))


@cache
def quotient_residue(pt, k):
    n, xyz = pt
    if not xyz[k]:
        return (1, -1, 0)
    if 0 in xyz:
        return (1, 0, int(bool(xyz[(k + 1) % 3])))
    f = field(n)
    x = f.product(xyz[(k + 1) % 3], f.power(xyz[k], -1))
    y = f.product(xyz[(k + 2) % 3], f.power(xyz[k], -1))
    t, v = f.product(x, y), f.power(x, P)
    if P == 31 and n == 10 and t == 1:
        return conjugacy(2, 1, 2)
    return conjugacy(n, t, v)


@cache
def quotient_columns(pt, m, shallow):
    n, t, _ = pt
    f = field(n)
    columns = [0] * (n * m)
    for i in range(1, G + 1):

        def coefficient(l):
            if t == -1:
                assert l < 2 * P
                order = 2 * (G - i)
                return int(l == order or ((i - 1) % 2 and l == order + P))
            if l > i - 1 or comb(i - 1, l) % 2 == 0:
                return 0
            return f.power(t, i - 1 - l)

        for j in range(1, m + 1):
            first = coefficient(j - 1)
            square = coefficient(2 * j - 1) if shallow else 0
            for h in range(n):
                u = 1 << h
                val = f.product(first, u) ^ f.product(square, f.power(u, 2))
                columns[(j - 1) * n + h] |= f.traces[val] << (i - 1)
    return tuple(columns)


def quotient_test(D, W):
    # A primitive quintic cusp collapses to a rational residue on H.
    for k in range(3):
        mult = Counter()
        source = {}
        for pt, m in D:
            q = quotient_residue(pt, k)
            mult[q] += m * (pt[0] // q[0])
            source[q] = pt
        dim = 0
        forces_cusp = False
        anomalous = []
        for q, m in mult.items():
            n, t, v = q
            if t == -1:
                dim += m // 2
                forces_cusp |= bool(m % 2)
                continue
            opp = conjugacy(n, t, v ^ 1)
            if opp == q:
                dim += n * m // 2
            else:
                if q < opp:
                    dim += n * min(m, mult[opp])
                excess = m - mult[opp]
                if excess > 0:
                    if t == 0:
                        forces_cusp = True
                    else:
                        anomalous.append((source[q], excess))
        if not forces_cusp and not anomalous:
            continue
        ranks = []
        for shallow in (True, False):
            cols = sum((quotient_columns(pt, m, shallow) for pt, m in mult.items()), ())
            span = basis([W, *cols])
            ranks.append(len(cols) + 1 - len(span))
        if ranks != [dim, dim]:
            continue
        if not anomalous:
            return "quotient forces a cusp"
        factor, digit = next_padding_digit(anomalous)
        if factor > 1 and remainder((digit >> (k * G)) % (1 << G), span):
            return "excluded by quotient reference digit"
    return None


def check(d, W=None, *, project=None):
    return classify_disks(d, divisors(d), effective_count(d), W, project=project)


def classify_disks(d, residues, expected_count, W=None, *, project=None):
    """Classify the supplied degree-d disks and check their count."""
    if project is None:
        assert W is not None
        project = int
    planes = [] if W is None else [W << (G * k) for k in range(3)]
    counts = Counter()
    survivors = []
    for D in residues:
        unusual = [(pt, m) for pt, m in D if pt[0] > 2]
        target = 0
        for pt, m in unusual:
            if m % 2:
                target ^= offset(pt)
        shallow = sum((columns(pt, m, True) for pt, m in D), ())
        B = basis(planes + [project(v) for v in shallow])
        if remainder(project(target), B):
            counts["excluded at first digit"] += 1
            continue
        deep = sum((columns(pt, m, False) for pt, m in D), ())
        H = basis(planes + [project(v) for v in deep])
        k1, k2 = d + len(planes) - len(B), d + len(planes) - len(H)
        if not unusual and (k1, k2) == (0, 0):
            counts["isolated reference"] += 1
            continue
        dimension, padding = remove_permutation_fibers(D)
        if k1 == k2 == dimension:
            exceptional = [(pt, m) for pt, m in padding if pt[0] > 2]
            if not exceptional:
                counts[
                    f"permutation pullback of degree {6 * dimension} with standard padding"
                ] += 1
                continue
            power, digit = next_padding_digit(exceptional)
            if power > 1 and remainder(project(digit), H):
                counts[f"excluded at digit {power.bit_length()}"] += 1
                continue
        if (
            P == 31
            and unusual
            and all(pt[0] in (5, 10) for pt, m in unusual)
            and k1 == k2 == 0
        ):
            counts["isolated nonrational torsion reference"] += 1
            continue
        if W is not None:
            reason = quotient_test(D, W)
            if reason:
                counts[reason] += 1
                continue
        survivors.append(D)
    counts["unresolved"] = len(survivors)
    assert sum(counts.values()) == expected_count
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
    verified = 15 if P == 29 else 13
    for d in args.degrees or range(2, verified + 1):
        if not 1 <= d <= (17 if P == 29 else 14):
            parser.error(
                "supported degrees are 1–17 for exponent 29 and 1–14 for exponent 31"
            )
        out = check(d, W)
        if d <= verified:
            assert not out
        if out:
            print("First unresolved disks:", out[:4], flush=True)
