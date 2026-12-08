"""Certify irreducibility of selected Mirimanoff invariant polynomials over Q."""

from math import comb

from flint import fmpz, nmod_poly


def invariant_coefficients(p):
    """Coefficients of T_p(J) in increasing order of degree."""
    assert p >= 11 and fmpz(p).is_prime()
    first = 1 if p % 6 == 5 else 2
    coefficients = []
    for a in range(first, (p - 3) // 2 + 1, 3):
        b = (p - 2 * a) // 3
        coefficient, remainder = divmod(comb(a + b, a), a + b)
        assert remainder == 0
        coefficients.append(coefficient)
    assert coefficients[-1] == 1
    return coefficients


def certify(p, auxiliary_primes):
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
        for factor, multiplicity in factors:
            product *= factor**multiplicity
            for _ in range(multiplicity):
                subset_sums |= subset_sums << factor.degree()
        assert product == polynomial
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
