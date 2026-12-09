"""Integral critical rings and factorwise discriminant and resultant checks."""

from fractions import Fraction
from math import prod

from critical_index import critical_disks
from flint import fmpz, fmpz_mat, fmpz_mod_poly_ctx, fmpz_mpoly_ctx, fmpz_poly

X = fmpz_poly([0, 1])
RING = fmpz_mpoly_ctx.get(["t", "s"])
T, S = RING.gens()


def transformed(poly):
    """(1+t)^deg(f) f(t/(1+t)) with its formal homogeneous degree."""
    d = poly.degree()
    return sum(c * X**i * (1 + X) ** (d - i) for i, c in enumerate(poly.coeffs()))


def quotient_group(modulus, relations):
    """Invariant factors of Z[t]/(monic modulus, relations), omitting ones."""
    n = modulus.degree()
    rows = []
    for value in relations:
        value %= modulus
        for _ in range(n):
            rows.append([value[i] for i in range(n)])
            value = value.left_shift(1) % modulus
    hnf = fmpz_mat(rows).hnf()
    square = fmpz_mat([[hnf[i, j] for j in range(n)] for i in range(n)])
    assert square.det() != 0
    smith = square.snf()
    factors = tuple(int(smith[i, i]) for i in range(n) if smith[i, i] != 1)
    assert prod(factors) == abs(square.det())
    return factors


def cyclotomic_index(n):
    full = 1
    for ell, exponent in fmpz(n).factor():
        full *= int(ell) ** sum(n // int(ell) ** j for j in range(1, exponent + 1))
    assert full % n == 0
    return full // n


def check_cyclotomic_index(n):
    components = [
        fmpz_poly.cyclotomic(m) for m in range(1, n + 1) if n % m == 0 and m != 2
    ]
    rows = []
    for phi in components:
        powers = [(X**j) % phi for j in range(n - 1)]
        rows.extend([value[i] for value in powers] for i in range(phi.degree()))
    assert abs(fmpz_mat(rows).det()) == cyclotomic_index(n)


def as_multivariate(f):
    return RING.from_dict({(i, 0): int(c) for i, c in enumerate(f.coeffs()) if c})


def check_pair(p, f, g):
    n = p - 1
    assert f.leading_coefficient() == 1 and g
    h = (X**n - 1) // (X + 1)
    u, v = transformed(f), transformed(g)
    direct = quotient_group(f, [g])
    assert direct == quotient_group(h, [u, v])
    resultant = int(abs(f.resultant(g)))
    assert prod(direct) == resultant
    split_order = 1
    for m in range(1, n + 1):
        if n % m or m == 2:
            continue
        phi = fmpz_poly.cyclotomic(m)
        split_order *= prod(quotient_group(phi, [u, v]))
    assert split_order % resultant == 0
    distortion = split_order // resultant
    index = cyclotomic_index(n)
    assert index % distortion == 0
    # Independent calculation of the scalar ideal norms by Gauss content.
    pencil = as_multivariate(h).resultant(
        as_multivariate(u % h) + S * as_multivariate(v % h), "t"
    )
    assert abs(pencil.content()) == split_order
    return distortion


def split_contributions(p, ordinary_index_primes):
    """Prime exponents available to a rational cut, grouped by cyclotomic order."""
    n = p - 1
    primes = [int(ell) for ell, _ in fmpz(n).factor()]
    by_order = {}
    for q in ordinary_index_primes:
        assert fmpz(q).is_prime() and (6 * n) % q
        t = fmpz_mod_poly_ctx(q).gen()
        for phi, depth, kind in critical_disks(p, q):
            if kind != "split":
                continue
            order = n
            for ell in primes:
                while order % ell == 0 and pow(t, order // ell, phi) == 1:
                    order //= ell
            budget = by_order.setdefault(order, {})
            budget[q] = budget.get(q, 0) + phi.degree() * (depth // 2)
    return by_order


def log_upper(value):
    """A rational upper bound using log 2 < 7/10."""
    assert value >= 1
    return Fraction(7 * (value - 1).bit_length(), 10)


def surviving_degrees(p, by_order, exceptional_index):
    norm_bounds = {}
    local_bounds = {}
    for m, budget in by_order.items():
        phi = fmpz_poly.cyclotomic(m)
        norm_bounds[m] = phi.degree() + 6 * log_upper(
            sum(abs(int(c)) for c in phi.coeffs())
        )
        local_bounds[m] = sum(a * log_upper(q) for q, a in budget.items())
    index_cost = sum(a * log_upper(q) for q, a in exceptional_index.items())
    n = p - 1
    prime_powers = {int(q): a for q, a in fmpz(n).factor()}
    per_root = sum(
        (prime_powers.get(q, 0) + 2) * log_upper(q)
        for q in {2, 3} | prime_powers.keys()
    )
    for q, a in prime_powers.items():
        if q >= 5:
            per_root += Fraction(int(fmpz(n // q**a).euler_phi()), 2) * log_upper(3)
    b = 1 if p % 6 == 5 else 2
    constant = 1 if b == 1 else n // 6
    support_only = []
    weighted = []
    for d in range(6, (p - 3 - 2 * b) // 2 + 1, 6):
        cost = min(index_cost, d * per_root)
        loss = Fraction(7, 10) + log_upper(d * (d + 1) // 2)
        loss += (2 * b * log_upper(constant) + 1 + cost) / d
        necessary = p - 2 * d + Fraction(2 * d**2, p) - 6 * loss
        if sum(norm_bounds.values()) >= necessary:
            support_only.append(d)
        weighted_upper = sum(
            min(norm_bounds[m], 6 * local_bounds[m] / d) for m in by_order
        )
        if weighted_upper >= necessary:
            weighted.append(d)
    return support_only, weighted


def check_order_coverage():
    # Complete ordinary index supports from index_certificate.py. Its --extra
    # option also recomputes every omitted-prime index used below.
    cases = [
        (347, [1039], {173, 346}),
        (1009, [17, 71, 337], {9, 36, 144, 504}),
        (1051, [701], set()),
    ]
    exceptional = {347: {}, 1009: {2: 924, 3: 24, 7: 90}, 1051: {2: 36, 5: 6, 7: 6}}
    for p, ordinary, expected in cases:
        by_order = split_contributions(p, ordinary)
        orders = set(by_order)
        assert orders == expected
        remaining, weighted = surviving_degrees(p, by_order, exceptional[p])
        assert not weighted and bool(remaining) == (p == 347)
        weight = sum(int(fmpz(m).euler_phi()) for m in orders)
        print(
            f"p={p}, possible orders {sorted(orders)}, weight {weight}, "
            f"{len(remaining)} degrees survive the support test, {len(weighted)} the weighted test."
        )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    checked = []
    for p in [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        check_cyclotomic_index(p - 1)
        b = 1 if p % 6 == 5 else 2
        poly = (X**p + (1 - X) ** p - 1) // p
        standard = X * (X - 1) * (X**2 - X + 1) ** b
        residual = poly // standard
        cuts = [
            ("residual discriminant", residual, residual.derivative()),
            ("standard cut", residual, standard),
        ]
        # Translating the target leaves the critical ring unchanged and gives
        # genuine rational splits, with the same set of critical centers.
        for r in [2, 3]:
            f = (X - r) * (X - (1 - r))
            g, rem = divmod(poly - poly(r), f)
            assert rem == 0
            cuts.extend(
                [
                    (f"translated cut {r}", f, g),
                    (f"translated disc {r}", g, g.derivative()),
                ]
            )
        for label, f, g in cuts:
            error = check_pair(p, f, g)
            checked.append((p, label, error))
    print(
        f"Matched full additive groups and norm contents for {len(checked)} cuts and discriminants."
    )
    errors = [case for case in checked if case[2] > 1]
    assert (13, "residual discriminant", 16) in errors
    print(
        f"Nontrivial cyclotomic order corrections in {len(errors)} cases; first examples {errors[:5]}."
    )
    check_order_coverage()


if __name__ == "__main__":
    main()
