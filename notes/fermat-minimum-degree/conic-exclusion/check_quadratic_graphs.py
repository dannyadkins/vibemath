"""Finite height and orbit checks for the rational quadratic-graph argument."""

from check_height_resultants import height_interval
from flint import fmpz, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])


def certify_irreducible(poly):
    degree = poly.degree()
    surviving = (1 << (degree // 2 + 1)) - 2
    for q in range(2, 300):
        if not fmpz(q).is_prime() or poly.leading_coefficient() % q == 0:
            continue
        f = nmod_poly([int(c) % q for c in poly.coeffs()], q)
        unit, factors = f.factor()
        product = nmod_poly([unit], q)
        possible = 1
        for g, multiplicity in factors:
            product *= g**multiplicity
            for _ in range(multiplicity):
                possible |= possible << g.degree()
        assert f == product
        surviving &= possible
        if surviving == 0:
            return
    raise ArithmeticError(f"Modular degrees did not certify degree {degree}")


def check_sections():
    for a, b, c, d, cusp0, cusp1, sixth, degree in [
        (1, 0, 2, 1, 0, 0, 0, 58),
        (1, 0, -1, 1, 0, 1, 0, 57),
        (1, 0, 1, 1, 2, 0, 0, 56),
        (1, -2, 2, 1, 0, 0, 1, 56),
        (-1, 0, 1, 1, 2, 1, 0, 55),
        (5, 11, 257, 29, 0, 0, 0, 58),
    ]:
        section = (d * X) ** 29 + (a * X**2 + b * X + c) ** 29 - d**29
        trivial = X**cusp0 * (X - 1) ** cusp1 * (X**2 - X + 1) ** sixth
        poly, rem = divmod(section, trivial)
        assert not rem and poly.degree() == degree and poly.gcd(trivial) == 1
        certify_irreducible(poly)
        print(f"Exponent 29, coefficients {(a, b, c, d)}, residual degree {degree}")


def check_heights():
    # Each example has M equal to an exact integral multiple of log 2.
    for a, b, c, d, p in [
        (3, -1, 16, 5, 11),
        (2, 3, 5, 32, 29),
        (5, 11, 256, 29, 59),
        (11, 13, 2**40, 3 * 2**17, 89),
    ]:
        if abs(c) > abs(a) + abs(b) + d:
            mass = abs(c)
        else:
            assert abs(a) + abs(b) + abs(c) < d
            mass = d
        assert mass & (mass - 1) == 0
        target = (p - 1) * (mass.bit_length() - 1)
        g = a * X**2 + b * X + c
        u = d**p * X ** (p - 1) + g ** (p - 1) * g.derivative()
        lo, hi = height_interval(u, iterations=6)
        print(
            f"Critical height minus (p-1)M in bits, p={p}: [{lo - target}, {hi - target}]"
        )
        # Compare both endpoints of the root-squaring enclosure with the
        # target, allowing the local coefficient contribution in the upper bound.
        assert lo >= target - 5
        assert hi <= target + (d + abs(2 * a) + abs(b)).bit_length() + 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_sections()
    check_heights()
