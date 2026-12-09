"""Fermat intersection with Q = ((p+1)/6) S^2 at p = 5 mod 6."""

from fractions import Fraction
from math import comb

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly


def leading(p):
    """Coefficient of R^(m-1) in the specialized p-th power sum."""
    m, a = (p - 2) // 3, (p + 1) // 6
    total = Fraction(0)
    for j in range(3):
        i, k = 5 - 2 * j, m - 1
        length = i + j + k
        total += Fraction(p * comb(length, k) * comb(i + j, j) * (-a) ** j, length)
    assert total.denominator == 1 and total
    assert 120 * total == p * m * (m + 1) * (3 * m + 1) * (2 * m + 1)
    return total.numerator


def coordinate_polynomial(p):
    x = fmpz_poly([0, 1])
    a = (p + 1) // 6
    r = x**3 - x**2 + a * x
    u, v, w = fmpz_poly([3]), fmpz_poly([1]), fmpz_poly([1 - 2 * a])
    for _ in range(3, p + 1):
        u, v, w = v, w, w - a * v + r * u
    assert w.degree() == p - 5 and w.leading_coefficient() == leading(p)
    return w


def quadratic_obstruction(p, q):
    """Test every x in F_(q^2) with one gcd; leading coefficient is a unit."""
    assert fmpz(q).is_prime() and leading(p) % q
    x = nmod_poly([0, 1], q)
    one = x**0
    modulus = x ** (q * q) - x
    s, t = 1 - x, x * x - x + (p + 1) // 6
    low, high, power = 2 * one, s, one
    for digit in bin(p)[2:]:
        even = (low * low - 2 * power) % modulus
        odd = (low * high - s * power) % modulus
        next_even = (high * high - 2 * t * power) % modulus
        power = power * power % modulus
        if digit == "0":
            low, high = even, odd
        else:
            low, high, power = odd, next_even, power * t % modulus
    g = (x.pow_mod(p, modulus) + low).gcd(modulus)
    return g.degree()


def check_orbit(p):
    f = coordinate_polynomial(p)
    auxiliary = {
        11: (2, 17),
        17: (3, 5, 19),
        23: (3, 19),
        29: (2, 23, 79),
        41: (23,),
        89: (3, 5, 13),
    }
    possible = (1 << (f.degree() // 2 + 1)) - 2
    for q in auxiliary[p]:
        assert fmpz(q).is_prime() and f.leading_coefficient() % q
        poly = nmod_poly(f.coeffs(), q)
        unit, factors = poly.factor()
        product = nmod_poly([unit], q)
        bits = 1
        ring = fmpz_mod_poly_ctx(q)
        for factor, e in factors:
            assert ring([int(c) for c in factor.coeffs()]).is_irreducible()
            product *= factor**e
            for _ in range(e):
                bits |= bits << factor.degree()
        assert product == poly
        possible &= bits
    assert possible == 0
    for q in range(3, 500, 2):
        if not fmpz(q).is_prime() or leading(p) % q == 0:
            continue
        for root in range(q):
            if f(root) % q or f.derivative()(root) % q == 0:
                continue
            disc = 1 + 2 * root - 3 * root**2 - 4 * ((p + 1) // 6)
            if pow(disc, (q - 1) // 2, q) == q - 1:
                return q, root
    raise AssertionError("Missing nonsquare residue witness")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (11, 17, 23, 29, 41, 89):
        print("single ordered orbit", p, 2 * (p - 5), "local witness", check_orbit(p))
    for p in (29, 41, 89, 65537):
        for q in range(2, 100):
            if (
                fmpz(q).is_prime()
                and leading(p) % q
                and quadratic_obstruction(p, q) == 0
            ):
                print("no quadratic conic point", p, "modulo", q)
                break
        else:
            raise AssertionError("Missing degree-two obstruction")
