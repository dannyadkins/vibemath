"""Residue tests for the cuspidal descent on F_29/S_3 (python-flint)."""

from itertools import combinations_with_replacement
from math import isqrt, prod

from flint import fq_default_ctx, fq_default_poly_ctx, nmod_poly
from quotient_jets import equation_and_forms

P = 29
CUSP = (0, 1, 0)
CUBE = (0, 0, 1)


def root_of_order(field, order, field_order):
    """Find an element of the indicated prime order in this finite field."""
    exponent = (field_order - 1) // order
    for a in range(field.characteristic()):
        candidate = field.gen() + field(a)
        if candidate != 0:
            root = candidate**exponent
            if root != 1 and root**order == 1:
                return root
    raise ArithmeticError("No root found on the tested affine line")


def cusp_polynomial(eta, point):
    s, b, c = point
    return (
        (eta - 2) * (s**3 * c + b**3)
        + (s * b) ** 2
        + (eta**2 - 5 * eta + 4) * (s * b * c)
        + (eta - 1) ** 3 * c**2
    )


def quotient_equation():
    newton, _ = equation_and_forms(P)
    return [(i, j, h, int(value)) for (i, j, h), value in newton.terms()]


def prime_field_points(q, equation):
    """All points, including both coordinate axes of the weighted line s=0."""
    yield CUSP
    yield CUBE
    for u in range(1, q):
        if sum(c * pow(u, j + h, q) for i, j, h, c in equation if i == 0) % q == 0:
            yield (0, u, u)
    columns = [
        nmod_poly(
            [sum(c for _, j, k, c in equation if j == a and k == h) for a in range(15)],
            q,
        )
        for h in range(10)
    ]
    for b in range(q):
        poly = nmod_poly([int(f(b)) for f in columns], q)
        assert not poly.is_zero()
        for c, _ in poly.roots():
            yield (1, b, int(c))


def residues_at_prime(q, f, equation):
    """A zero cusp factor can be discarded by comparing all remaining ratios."""
    field = fq_default_ctx(q, f)
    order = q**f
    n = (order - 1) // P
    zeta = root_of_order(field, P, order)
    etas = [zeta**i + zeta ** (-i) for i in range(1, 15)]
    anchors = [[cusp_polynomial(e, pt) ** n for e in etas] for pt in (CUSP, CUBE)]
    out = [[], []]
    total = 0
    for pt in prime_field_points(q, equation):
        total += 1
        vals = [cusp_polynomial(e, pt) ** n for e in etas]
        support = [i for i, a in enumerate(vals) if a != 0]
        assert len(support) >= 13
        j = support[0]
        for disk, target in enumerate(anchors):
            if all(vals[i] * target[j] == vals[j] * target[i] for i in support):
                out[disk].append(pt)
    return total, out


def split_residues(q, equation):
    """Use integer residues when all 29th roots of unity belong to the prime field."""
    n = (q - 1) // P
    root = next(pow(k, n, q) for k in range(2, q) if pow(k, n, q) != 1)
    assert pow(root, P, q) == 1
    etas = [(pow(root, i, q) + pow(root, -i, q)) % q for i in range(1, 15)]
    targets = [
        [pow(cusp_polynomial(e, pt), -n, q) for e in etas] for pt in (CUSP, CUBE)
    ]
    total = 0
    out = [[], []]
    for pt in prime_field_points(q, equation):
        total += 1
        active = [True, True]
        first = [None, None]
        for i, eta in enumerate(etas):
            v = pow(cusp_polynomial(eta, pt), n, q)
            if not v:
                continue
            for k in range(2):
                if active[k]:
                    digit = v * targets[k][i] % q
                    if first[k] is None:
                        first[k] = digit
                    elif first[k] != digit:
                        active[k] = False
            if not any(active):
                break
        for k in range(2):
            if active[k]:
                assert first[k] is not None
                out[k].append(pt)
    return total, out


def line_image(u, ring, exponent):
    """Power the coordinates of the line orbit (0,u,u) and evaluate its symmetric functions."""
    t = ring.gen()
    modulus = t**3 + ring([u]) * t - ring([u])
    value = t.pow_mod(exponent, modulus)
    square = value**2 % modulus

    def trace(poly):
        return 3 * poly[0] - 2 * u * poly[2]

    s = trace(value)
    return s, (s**2 - trace(square)) / 2, u**exponent


def signatures_of_pairs(q):
    """Test the full rational symmetric square over F_q, including conjugate pairs."""
    assert pow(q, 7, P) == 1 and q % P != 1
    field = fq_default_ctx(q, 14)
    ring = fq_default_poly_ctx(field)
    order = q**14
    zeta = root_of_order(field, P, order)
    etas = [zeta**i + zeta ** (-i) for i in range(1, 15)]
    power = (order - 1) // P
    exponent = pow(P, -1, q**12 - 1)
    beta = next(
        v
        for j in range(q)
        if (v := (field.gen() + field(j)) ** ((order - 1) // (q * q - 1))) ** q != v
    )
    quad = [field(a) + field(b) * beta for b in range(q) for a in range(q)]
    assert len(set(quad)) == q * q
    digits = {zeta**i: i for i in range(P)}

    def signature(pt):
        vals = [cusp_polynomial(e, pt) for e in etas]
        assert all(a != 0 for a in vals)
        return tuple(digits[(a / vals[0]) ** power] for a in vals[1:])

    signatures = {"C": signature(CUSP), "W": signature(CUBE)}
    rational = ["C", "W"]
    pairs = []
    numbers = {u: i for i, u in enumerate(quad)}
    for i, u in enumerate(quad):
        if u == 0:
            continue
        conj = numbers[u**q]
        if i > conj:
            continue
        pt = line_image(u, ring, exponent)
        signatures[i] = signature(pt)
        if i == conj:
            rational.append(i)
        else:
            signatures[conj] = signature(tuple(v**q for v in pt))
            pairs.append((i, conj))
    pairs.extend(combinations_with_replacement(rational, 2))
    assert len(rational) == q + 1 and len(pairs) == q * q + q + 1

    def add(pair):
        a, b = pair
        return tuple(
            (v + w) % P for v, w in zip(signatures[a], signatures[b], strict=True)
        )

    targets = [add(pair) for pair in [("C", "C"), ("C", "W"), ("W", "W")]]
    assert len(set(targets)) == 3
    return [[pair for pair in pairs if add(pair) == target] for target in targets]


def pairs_at_split_prime(q, equation):
    """Test rational pairs and conjugate quadratic pairs using norms to the prime field."""
    field = fq_default_ctx(q, 2)
    ring = fq_default_poly_ctx(field)
    root = next(
        pow(k, (q - 1) // P, q) for k in range(2, q) if pow(k, (q - 1) // P, q) != 1
    )
    etas = [field((pow(root, i, q) + pow(root, -i, q)) % q) for i in range(1, 15)]
    logs = {field(pow(root, i, q)): i for i in range(P)}

    def digits(pt, quadratic):
        exp = ((q * q if quadratic else q) - 1) // P
        values = [cusp_polynomial(e, pt) for e in etas]
        return tuple(logs[v**exp] if v != 0 else None for v in values)

    def plus(a, b):
        return tuple(
            (v + w) % P if v is not None and w is not None else None
            for v, w in zip(a, b, strict=True)
        )

    ct, wt = digits(CUSP, False), digits(CUBE, False)
    targets = [plus(ct, ct), plus(ct, wt), plus(wt, wt)]

    def compatible(key, target):
        diffs = {(v - w) % P for v, w in zip(key, target, strict=True) if v is not None}
        return len(diffs) == 1

    degree_one = [(pt, digits(pt, False)) for pt in prime_field_points(q, equation)]
    out = [[], [], []]

    def test(pair, key):
        assert sum(v is not None for v in key) >= 12
        for j, t in enumerate(targets):
            if compatible(key, t):
                out[j].append(pair)

    for (pt, a), (pt2, b) in combinations_with_replacement(degree_one, 2):
        test((pt, pt2), plus(a, b))
    elements = [field(i) + field(j) * field.gen() for j in range(q) for i in range(q)]
    index = {b: i for i, b in enumerate(elements)}

    def consider(pt, coords, raw):
        conj = tuple(index[v**q] for v in coords)
        if raw < conj:
            test(raw, digits(pt, True))
            return 1
        return 0

    count = 0
    mixed = ring(
        [sum(c for i, j, h, c in equation if i == 0 and j + h == a) for a in range(16)]
    )
    for u, _ in mixed.roots():
        if u != 0:
            count += consider((0, u, u), (u,), (index[u],))
    bcols = [
        ring(
            [sum(c for _, j, h, c in equation if j == a and h == k) for a in range(15)]
        )
        for k in range(10)
    ]
    for n, b in enumerate(elements):
        if n > index[b**q]:
            continue
        poly = ring([a(b) for a in bcols])
        assert not poly.is_zero()
        for c, _ in poly.roots():
            count += consider((1, b, c), (b, c), (n, index[c]))
    return len(degree_one), count, out


def check():
    equation = quotient_equation()
    isolated = [P]
    for q in (7, 23, 53, 83, 103, 107):
        total, allowed = residues_at_prime(q, 7, equation)
        expected_w = [CUBE, (1, 85, 90)] if q == 103 else [CUBE]
        assert total == q + 1 and allowed == [[CUSP], expected_w]
        if q != 103:
            isolated.append(q)
    split = [
        q for q in range(30, 20001, 29) if all(q % i for i in range(2, isqrt(q) + 1))
    ]
    assert len(split) == 84
    for q in split:
        total, allowed = split_residues(q, equation)
        assert allowed == [[CUSP], [CUBE]], (q, total, allowed)
        if q in (59, 233, 349):
            assert (total, allowed) == residues_at_prime(q, 1, equation)
    modulus = prod(isolated + split)
    assert modulus**14 > 58 * 10**4641 and modulus**2 > 6 * 10**662
    print(
        f"Separated the two centers at {len(isolated) - 1} primes of order seven and {len(split)} split primes."
    )
    print(
        "Primitive height exceeds 10^4641 in the cusp class and 10^662 in the cube-root class."
    )

    for q in (7, 23):
        allowed = signatures_of_pairs(q)
        expected = (1, 1, 1) if q == 7 else (1, 1, 3)
        assert tuple(map(len, allowed)) == expected
        for choices, pair in zip(
            allowed, [("C", "C"), ("C", "W"), ("W", "W")], strict=True
        ):
            assert pair in choices
        print(
            f"q={q}: {q * q + q + 1} rational residue pairs; survivors per class {expected}."
        )
    for q, expected in [(59, (64, 1682)), (233, (267, 27550))]:
        rational, quadratic, allowed = pairs_at_split_prime(q, equation)
        assert (rational, quadratic) == expected
        assert allowed == [[(CUSP, CUSP)], [(CUSP, CUBE)], [(CUBE, CUBE)]]
        print(
            f"q={q}: {rational * (rational + 1) // 2 + quadratic} rational residue pairs; one survivor per class."
        )


if __name__ == "__main__":
    check()
