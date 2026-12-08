"""Exact residual factors for five fixed diagonal Fermat families."""

from math import comb

from flint import fmpz_poly
from sympy import primerange


def power_sum(a, b, c, m, n, p):
    """a(1+mT)^p + b(1+nT)^p - c, in ascending powers of T."""
    coeffs = [comb(p, j) * (a * m**j + b * n**j) for j in range(p + 1)]
    coeffs[0] -= c
    return fmpz_poly(coeffs)


def verify():
    t = fmpz_poly([0, 1])
    examples = 0
    for p in primerange(11, 101):
        section = t**p + (1-t)**p
        torsion_order = 2 if p % 6 == 1 else 1
        trivial = t * (t-1) * (t*t-t+1)**torsion_order
        families = [
            ((1, 1, 1), section-1, trivial, p-3-2*torsion_order),
            ((1, 1, 2), power_sum(1, 1, 2, 1, -1, p), t*t, p-3),
            ((2, 3, 5), power_sum(2, 3, 5, 3, -2, p), t*t, p-2),
            ((1, 1, 3), section-3, fmpz_poly([1]), p-1),
            ((2, 3, 7), 3*t**p + (2 * 2**p - 7), fmpz_poly([1]), p),
        ]
        for triple, poly, forced, degree in families:
            residual, remainder = divmod(poly, forced)
            assert remainder == 0 and residual.degree() == degree, (triple, p)
            factors = residual.factor()[1]
            assert [(f.degree(), m) for f, m in factors] == [(degree, 1)], (triple, p)
            examples += 1
    print(f"Verified {examples} irreducible residuals across five coefficient triples.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
