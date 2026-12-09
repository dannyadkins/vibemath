"""Exact content tests and root-squaring height intervals for Fermat sections."""

from fractions import Fraction

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_poly

CTX = fmpz_mpoly_ctx.get(("x", "y"))
X, Y = CTX.gens()
T = fmpz_poly([0, 1])


def in_y(poly):
    coeffs = [0] * (int(poly.degrees()[1]) + 1)
    for (i, j), c in poly.to_dict().items():
        assert i == 0
        coeffs[j] = c
    return fmpz_poly(coeffs)


def reduce_mod(poly, p):
    return nmod_poly(poly.coeffs(), p)


def check_content(p, translated):
    """Input in translated variables, so the first coefficient is independent of elimination."""
    d = max(sum(exp) for exp in translated.to_dict())
    assert d < p
    f = translated.compose(X + Y - 1, Y)
    coeffs = translated.to_dict()
    r = min(i for (i, j), c in coeffs.items() if c % p)
    first = fmpz_poly([coeffs.get((r, j), 0) for j in range(d + 1)])
    b = ((1 - T) ** p + T**p - 1) // p
    resultant = in_y((X**p + Y**p - 1).resultant(f, "x"))
    assert resultant.content() == p**r
    reduced = reduce_mod(resultant // (p**r), p)
    assert (
        reduced == (-1) ** (p * r) * reduce_mod(b, p) ** r * reduce_mod(first, p) ** p
    )


def height_interval(poly, iterations=6):
    """Bounds for the sum of absolute root heights with logarithms to base two."""
    degree = poly.degree()
    a = poly // poly.content()
    for _ in range(iterations):
        even = fmpz_poly(a.coeffs()[::2])
        odd = fmpz_poly(a.coeffs()[1::2])
        a = even**2 - T * odd**2
    mass = int(sum(abs(c) for c in a.coeffs()))
    assert mass > 0
    lower = mass.bit_length() - 1 - degree
    upper = (mass - 1).bit_length()
    return Fraction(lower, 2**iterations), Fraction(upper, 2**iterations)


def check_examples():
    count = 0
    for p in (7, 11, 17, 29):
        for r in range(p):
            check_content(p, X**r + p * (Y - 1))
            count += 1
        for r in range(5):
            check_content(p, X**r * (Y + 2 + X * (Y + 1)) + p * (X + 2 * Y - 1))
            count += 1
    print(count, "primitive reductions matched")

    for q, b in ((3, 3), (5, 4), (7, 2)):
        graph = -T + q**b * (1 + T**2)
        for n in (10, 28, 58):
            critical = graph**n * graph.derivative() + T**n
            assert critical.content() == q**b

    p = 29
    divided = reduce_mod(((1 - T) ** p + T**p - 1) // p, p)
    zeros = sum(not divided(i) for i in range(p))
    assert zeros == 2 and p * (p - zeros) == 783
    restriction = reduce_mod(T**2 - T + 3, p)
    assert (
        restriction.factor()[1] == [(restriction, 1)]
        and divided.gcd(restriction).degree() == 0
    )
    section = (T**2 + 2) ** p - T**p + 1
    assert section.degree() == 58 and section.factor()[1] == [(section, 1)]

    # In the first family the constant dominates, so m(f)=log H.
    # In the last case the branch has |x|=1 on the whole unit circle.
    examples = [
        (p, (Y - 2) * X**2 + (Y - 3) * X + height, height.bit_length() - 1)
        for p, height in ((11, 16), (29, 64), (59, 256))
    ]
    examples.append((29, (1 - 2 * Y) * X - (Y - 2), 1))
    for p, f, mahler_bits in examples:
        fermat = X**p + Y**p - 1
        critical = X ** (p - 1) * f.derivative("y") - Y ** (p - 1) * f.derivative("x")
        for h, exponent in ((fermat, p), (critical, p - 1)):
            poly = in_y(f.resultant(h, "x"))
            lower, upper = height_interval(poly)
            target = exponent * mahler_bits
            print(
                p,
                mahler_bits,
                exponent,
                "root height minus target in bits:",
                lower - target,
                upper - target,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_examples()
