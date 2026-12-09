"""The local factor filter and a bounded octic norm search at exponent 29."""

from itertools import product
from math import gcd

from flint import fmpz, fmpz_poly, nmod_poly


def lucas_polynomial():
    u = fmpz_poly([0, 1])
    previous, current = fmpz_poly([2]), fmpz_poly([1])
    for _ in range(2, 30):
        previous, current = current, current - u * previous
    return current


def local_shapes(lucas, degree=8):
    coeffs = [int(c) for c in (lucas - 1).coeffs()]
    assert all(c % 29 == 0 for c in coeffs)
    reduction = nmod_poly([c // 29 for c in coeffs], 29)
    unit, factors = reduction.factor()
    assert unit == 1 and all(m == 1 for _, m in factors)
    linear, second, quartic, octic = sorted(
        (f for f, _ in factors), key=lambda f: (f.degree(), int(f[0]))
    )
    assert linear == nmod_poly([0, 1], 29) and second == nmod_poly([-1, 1], 29)
    assert quartic == nmod_poly([17, 11, 10, 18, 1], 29)
    assert octic == nmod_poly([12, 12, 4, 23, 8, 11, 9, 6, 1], 29)
    shapes = []
    for e in range(degree // 8 + 1):
        for c in range((degree - 8 * e) // 4 + 1):
            remaining = degree - 8 * e - 4 * c
            for a in range(remaining + 1):
                shapes.append(
                    linear**a * second ** (remaining - a) * quartic**c * octic**e
                )
    assert len({tuple(f.coeffs()) for f in shapes}) == len(shapes)
    return shapes


def power29(n):
    root = abs(fmpz(n)).root(29)
    return root**29 == abs(n)


def search(height):
    if not 0 < height < 29:
        raise ValueError(
            "This small-height sweep uses a leading coefficient prime to 29."
        )
    lucas = lucas_polynomial()
    shapes = local_shapes(lucas)
    choices = [
        [i for i in range(-height, height + 1) if i % 29 == r] for r in range(29)
    ]
    tested = 0
    norm_matches = []
    for leading in range(1, height + 1):
        denominator = leading ** lucas.degree()
        for shape in shapes:
            slots = [choices[int(shape[i]) * leading % 29] for i in range(8)]
            for tail in product(*slots):
                if not tail[0] or gcd(leading, *tail) != 1:
                    continue
                h = fmpz_poly([*tail, leading])
                tested += 1
                numerator = int(h.resultant(lucas))
                common = gcd(numerator, denominator)
                if (
                    not numerator
                    or not power29(denominator // common)
                    or not power29(numerator // common)
                ):
                    continue
                norm_matches.append(h)
    return tested, norm_matches


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    count, matches = search(28)
    assert count == 28613 and not matches
    print(count, "primitive octics tested,", len(matches), "norm powers")
