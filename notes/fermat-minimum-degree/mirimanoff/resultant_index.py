"""Bound every integral factor resultant without factoring the invariant over Q."""

from math import gcd

from check_factor_degrees import invariant_coefficients
from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly


def trinomial_norms(n):
    """Generate auxiliary integers that split the discriminant into smaller pieces."""
    x = fmpz_poly([0, 1])
    for m in range(1, n + 1):
        if n % m:
            continue
        phi = fmpz_poly.cyclotomic(m)
        powers = [x**j % phi for j in range(m)]
        units = [j for j in range(m) if gcd(j, m) == 1]
        seen = set()
        for a in range(m):
            for b in range(a, m):
                if (a, b) in seen or gcd(a, b, m) != 1:
                    continue
                # Permuting 1,x^a,x^b and dividing by the first coordinate
                # preserves the absolute norm, as does cyclotomic conjugation.
                for c, d in ((a, b), (-a, b - a), (-b, a - b)):
                    seen.update(tuple(sorted((j * c % m, j * d % m))) for j in units)
                yield abs(phi.resultant(1 + powers[a] + powers[b]))


def collision_degree(polynomial, q):
    """Least residue degree that could divide both sides of an integral cut."""
    ring = fmpz_mod_poly_ctx(q)
    reduced = ring(polynomial.coeffs())
    unit, factors = reduced.factor()
    assert unit == 1
    lift = fmpz_poly([1])
    for f, multiplicity in factors:
        lift *= fmpz_poly([int(c) for c in f.coeffs()]) ** multiplicity
    difference = polynomial - lift
    assert all(c % q == 0 for c in difference.coeffs())
    correction = ring((difference // q).coeffs())
    return min(
        (f.degree() for f, e in factors if e > 1 and correction % f == 0),
        default=polynomial.degree() + 1,
    )


def cut_possible(p, k, index_bound, constant):
    """The integer form of the derivative/determinant lower bound."""
    d = 6 * k
    b = 1 if p % 6 == 5 else 2
    ncols = d * (d + 1) // 2
    power = (p - 2 * d) * d
    assert power >= 0
    # exp(A) >= 6^(1/6), exp(h) > 6/5 and exp(1) < 3.
    return index_bound**6 * 3 * constant ** (2 * b) * ncols**d * 5**power >= 6 ** (
        power + d * (d - 1) // 6
    )


def surviving_degrees(p):
    t = fmpz_poly(invariant_coefficients(p))
    disc = abs(t.resultant(t.derivative()))
    rest = disc
    collisions = []
    processed = 1

    def collect(aux):
        nonlocal rest, processed
        for q, _ in aux.factor_smooth(38):
            if rest % q or not q.is_prime():
                continue
            v = 0
            while rest % q == 0:
                rest //= q
                v += 1
            processed *= q**v
            if v >= 2:
                degree = collision_degree(t, q)
                if degree <= t.degree() // 2:
                    collisions.append((degree, q ** (v // 2)))

    collect(fmpz(6 * p * (p - 1)))
    for norm in trinomial_norms(p - 1):
        if rest == 1:
            break
        if norm > 1:
            part = rest.gcd(norm)
            if part > 1:
                collect(part)
    assert processed * rest == disc
    bounds = []
    for k in range(1, t.degree() // 2 + 1):
        bound = rest.isqrt()
        for degree, local in collisions:
            if k >= degree:
                bound *= local
        if cut_possible(p, k, bound, int(t[0])):
            bounds.append(k)
    return bounds, int(rest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    phi = fmpz_poly([1, 0, 1])
    assert collision_degree(phi * (phi + 3), 3) == 2
    assert collision_degree(phi**2 + 3, 3) == 5
    # The proof uses only polynomial identities, verified prime divisors of
    # the discriminant, and a square-root upper bound for any untreated part.
    for p in (
        67,
        97,
        137,
        157,
        173,
        179,
        193,
        197,
        199,
        211,
        223,
        227,
        229,
        233,
        239,
        241,
        251,
        257,
        269,
        281,
        293,
        307,
        401,
        431,
        499,
    ):
        degrees, rest = surviving_degrees(p)
        allowed = {157: {1, 2, 3}, 241: {1, 2, 3}, 499: {1}}
        assert set(degrees) <= allowed.get(p, set())
        print(p, degrees, "remaining discriminant bits", rest.bit_length())
