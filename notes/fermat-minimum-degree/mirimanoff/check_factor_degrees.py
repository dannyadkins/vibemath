"""Certify irreducibility of selected Mirimanoff invariant polynomials over Q."""

import re
from math import comb
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly


def invariant_coefficients(p):
    """Coefficients of T_p(J) in increasing order of degree."""
    assert p >= 11 and fmpz(p).is_prime()
    a = 1 if p % 6 == 5 else 2
    b = (p - 2 * a) // 3
    coefficient = 1 if a == 1 else (p - 1) // 6
    coefficients = []
    while True:
        coefficients.append(coefficient)
        if b == 1:
            break
        # Consecutive terms are (a+b-1)!/(a! b!), with (a,b) -> (a+3,b-2).
        coefficient, remainder = divmod(
            coefficient * (a + b) * b * (b - 1), (a + 1) * (a + 2) * (a + 3)
        )
        assert remainder == 0
        a, b = a + 3, b - 2
    for k in {0, len(coefficients) // 2, len(coefficients) - 1}:
        a = (1 if p % 6 == 5 else 2) + 3 * k
        b = (p - 2 * a) // 3
        assert coefficients[k] * (a + b) == comb(a + b, a)
    assert coefficients[-1] == 1
    return coefficients


def certify(p, auxiliary_primes, lean_certificate=None):
    coefficients = invariant_coefficients(p)
    degree = len(coefficients) - 1
    # A proper factorization has a monic factor of degree at most degree / 2.
    possible = (1 << (degree // 2 + 1)) - 2
    for q in auxiliary_primes:
        assert fmpz(q).is_prime()
        polynomial = nmod_poly([a % q for a in coefficients], q)
        unit, factors = polynomial.factor()
        assert unit == 1
        product = nmod_poly([1], q)
        subset_sums = 1
        degrees = []
        ring = fmpz_mod_poly_ctx(q) if lean_certificate is not None else None
        for factor, multiplicity in factors:
            product *= factor**multiplicity
            assert factor.leading_coefficient() == 1
            if ring is not None:
                assert ring([int(c) for c in factor.coeffs()]).is_irreducible()
            for _ in range(multiplicity):
                degrees.append(factor.degree())
                subset_sums |= subset_sums << factor.degree()
        assert product == polynomial
        if lean_certificate is not None:
            match = re.search(
                rf"^def mod{q}Degrees := \[([\d, ]+)\]$", lean_certificate, re.MULTILINE
            )
            assert match and sorted(degrees) == [int(d) for d in match[1].split(",")]
        possible &= subset_sums
        print(f"p={p}, q={q}, surviving positive degrees={possible.bit_count()}")
        if possible == 0:
            return
    raise ValueError(f"Modular tests left possible proper factors at p={p}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    assert invariant_coefficients(23) == [1, 14, 12, 1]
    certify(10009, (2, 3, 5, 7, 11, 13, 17, 19, 23, 29))
    certify(10037, (2, 3, 5, 7, 11, 13, 17))
    certificate = Path(__file__).with_name("ModularDegrees.lean").read_text()
    certify(65537, (3, 7, 5, 11), certificate)
