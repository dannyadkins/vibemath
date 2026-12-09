"""Check every smooth conic through the exceptional quadratic pair in characteristic 29."""

from collections import Counter
from itertools import product
from math import comb

from flint import fmpz_mod_poly_ctx, fq_default_ctx, nmod_poly

P = 29


def first_digit():
    x = nmod_poly([0, 1], P)
    digit = nmod_poly([0] + [(-1) ** k * (comb(P, k) // P) for k in range(1, P)], P)
    # X^(p^2)-X contains every monic irreducible of degree one or two once.
    assert digit.gcd(x.pow_mod(P**2, digit) - x) == x * (x - 1) * (x**2 - x + 1)
    assert digit.gcd(digit.derivative()) == 1
    assert (x**2 - x + 1).gcd(x.pow_mod(P, x**2 - x + 1) - x) == 1
    assert pow(2, P - 1, P**2) != 1


def contact(z, conjugate, inv_slope, b, c, d):
    # Lift the simple quadratic center x(0)=z on the conic.
    coeff = [z]
    for k in range(1, 6):
        residual = b * coeff[k - 1] + (c if k == 1 else d if k == 2 else 0)
        residual += sum(coeff[i] * coeff[k - i] for i in range(1, k))
        coeff.append(-residual * inv_slope)
        # Coefficient of u^(k-1) in x*y times the logarithmic differential,
        # using y=1+u-x and the Frobenius conjugate of z.
        numerator = (1 - conjugate) * coeff[k - 1]
        for i in range(k):
            weight = (conjugate if i <= 1 else 0) - coeff[i]
            numerator += weight * (k - i) * coeff[k - i]
        if not numerator.is_zero():
            return k
    raise AssertionError("The differential vanishes beyond order four")


def check_quadratic_centers():
    # Independent of the exhaustive p=29 conic test below. At every nonrational
    # center test the unique coefficient forced by the first jet and its neighbor.
    for p in [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        field = fq_default_ctx(p, 2, var="v")
        v = field.gen()
        tested = 0
        for a in range(p):
            for b in range(1, p):
                z = a + b * v
                conjugate = z**p
                trace = z + conjugate
                norm = z * conjugate
                inv_slope = (z - conjugate) ** -1
                d = -norm * (1 - trace + norm) * inv_slope**2 / 2
                assert contact(z, conjugate, inv_slope, -1, norm, d + 1) == 2
                expected = 5 if trace == 1 and norm == 1 else 3
                assert contact(z, conjugate, inv_slope, -1, norm, d) == expected
                tested += 1
        assert tested == p * (p - 1)
    print(
        "Quadratic contact formula verified at all nonrational centers for ten exponents."
    )


def main():
    first_digit()
    check_quadratic_centers()
    field = fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)([1, -1, 1]), var="z")
    z = field.gen()
    assert z**P == 1 - z
    inv_slope = (2 * z - 1) ** -1
    counts = Counter()
    exceptional = []
    for b, c, d in product(range(P), repeat=3):
        # Four times the homogeneous determinant is 3d-(b²+bc+c²).
        if (3 * d - b * b - b * c - c * c) % P == 0:
            continue
        r = contact(z, 1 - z, inv_slope, b, c, d)
        counts[r] += 1
        if r > 2:
            exceptional.append((b, c, d))
    assert counts == {1: 23520, 2: 27, 5: 1}, counts
    assert exceptional == [(P - 1, 1, pow(6, -1, P))]
    print("First-digit roots of degree at most two: 0, 1 and the roots of X²-X+1.")
    print(
        f"Smooth reductions through the quadratic pair by residual width: {dict(counts)}"
    )
    print(f"Unique exceptional (b, c, d): {exceptional[0]}.")


if __name__ == "__main__":
    main()
