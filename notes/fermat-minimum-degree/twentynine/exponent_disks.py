"""Check the charts of the permutation quotient over the exponent prime."""

from math import comb

from flint import fmpz_mpoly_ctx, nmod_poly
from quotient_jets import equation_and_forms


def standard_charts(p):
    """Normalize the actual Newton equation without its pure s^p term."""
    equation, _ = equation_and_forms(p)
    ctx = fmpz_mpoly_ctx.get(("z", "u"))
    z, u = ctx.gens()
    cusp = ctx.constant(0)
    cube = ctx.constant(0)
    mixed = nmod_poly([], p)
    x = nmod_poly([0, 1], p)
    g = (p - 1) // 2
    k = p // 6
    for (i, j, h), value in equation.terms():
        assert i + 2 * j + 3 * h == p
        if i == p:
            assert value == 1
            continue
        coefficient, remainder = divmod(int(value), p)
        assert remainder == 0
        cusp += coefficient * z ** (g - j - h) * u**h
        if p % 6 == 5:
            cube += coefficient * z ** (2 * k + 1 - h) * u**j
        else:
            exponent, remainder = divmod(2 * i + j - 2, 3)
            assert exponent >= 0 and remainder == 0
            cube += coefficient * z**exponent * u**i
        if i == 0:
            mixed += coefficient * x ** (j + h)
    cusp0 = sum(int(v) * u**j for (i, j), v in cusp.terms() if i == 0)
    cube0 = sum(int(v) * u**j for (i, j), v in cube.terms() if i == 0)
    assert cusp0 == (-1) ** g * (1 - u)
    assert cube0 == (k + 1 - u if p % 6 == 5 else u + k)
    mixed = mixed.right_shift(next(i for i, v in enumerate(mixed) if v))
    return cusp, cube, mixed * pow(int(mixed.leading_coefficient()), -1, p)


def check_lifts(p, cusp, cube):
    """Lift one parameter of valuation one and one of valuation two in each chart."""
    g, k = (p - 1) // 2, p // 6
    for z in (p, 2 * p**2):
        for chart, base, degree, power in (
            (cusp, 1, g, 0),
            (cube, k + 1, 2 * k + 1, 0) if p % 6 == 5 else (cube, -k, 4 * k, p),
        ):
            check_unique_digits(p, chart, z, base, degree, power)


def check_unique_digits(p, chart, z, base, degree, power):
    coefficient = z**degree // p

    def value(u):
        return int(chart(z, u)) + coefficient * u**power

    u = base % p
    for precision in range(1, 5):
        modulus = p**precision
        assert value(u) % modulus == 0
        lifts = [
            u + modulus * j
            for j in range(p)
            if value(u + modulus * j) % (p * modulus) == 0
        ]
        assert len(lifts) == 1
        u = lifts[0]


def check_29(mixed):
    p = 29
    x = nmod_poly([0, 1], p)
    assert mixed == x**4 - 22 * x**3 + 66 * x**2 - 30 * x + 1
    assert (x.pow_mod(p**4, mixed) - x) % mixed == 0
    assert (x.pow_mod(p**2, mixed) - x).gcd(mixed) == 1
    divided = nmod_poly([0] + [comb(p, i) // p for i in range(1, p)], p)
    residual, remainder = divmod(divided, x * (x + 1) * (x**2 + x + 1))
    assert not remainder
    assert [(f.degree(), e) for f, e in residual.factor()[1]] == [(8, 1)] * 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (11, 13, 17, 19, 23, 29, 31, 37):
        cusp, cube, mixed = standard_charts(p)
        check_lifts(p, cusp, cube)
        if p == 29:
            check_29(mixed)
        print(
            f"{p}: verified both standard charts; mixed factor degrees {[(f.degree(), e) for f, e in mixed.factor()[1]]}"
        )
