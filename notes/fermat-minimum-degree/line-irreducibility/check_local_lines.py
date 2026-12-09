"""Certify quadratic factors locally and a degree-p Eisenstein section globally."""

from math import comb, gcd, prod

from flint import fmpz_poly

T = fmpz_poly([0, 1])
OMEGA = T**2 + T + 1
AUXILIARY = 7


def power_mod(base, exponent):
    return base**exponent % OMEGA


def vq(n, q):
    if n == 0:
        raise ValueError("A finite valuation is required")
    order = 0
    while n % q == 0:
        n //= q
        order += 1
    return order


def assert_hensel(value, derivative, q):
    """Test F/F'^2 in q Z_q[omega], at both places when q splits."""
    conjugate = derivative(-1 - T) % OMEGA
    norm = derivative * conjugate % OMEGA
    assert norm.degree() == 0 and norm[0]
    numerator = value * conjugate**2 % OMEGA
    divisor = q ** (2 * vq(int(norm[0]), q) + 1)
    assert all(int(a) % divisor == 0 for a in numerator.coeffs())


def example(p):
    places = sorted({2, 3, 5, 13, 29, 59, p})
    if p % 6 == 5:
        shift = 0
        modulus = 3 * p**2 * prod(places)
        initial = 1
    else:
        shift = prod(q ** (2 * vq(p * (p - 1), q) + 3) for q in places)
        modulus = shift**3
        initial = 1 - (p - 1) // 2 * shift**2
    # Lift the local line coefficients to the auxiliary Eisenstein classes.
    ell = AUXILIARY
    a = initial + modulus * (((1 + ell - initial) * pow(modulus, -1, ell**2)) % ell**2)
    c = 1 + modulus * (-pow(modulus, -1, ell) % ell)
    assert gcd(modulus, ell) == 1
    coefficients = [
        int(j == 0) + int(j == p) - comb(p, j) * a ** (p - j) * c**j
        for j in range(p + 1)
    ]
    assert coefficients[-1] % ell
    assert all(v % ell == 0 for v in coefficients[:-1])
    assert coefficients[0] % ell**2 != 0
    centre = T + shift
    value = (1 + power_mod(centre, p) - power_mod(a + c * centre, p)) % OMEGA
    derivative = p * (power_mod(centre, p - 1) - c * power_mod(a + c * centre, p - 1))
    assert value and derivative and derivative.degree() <= 1
    for q in places:
        assert_hensel(value, derivative, q)
    print(f"p={p}, Eisenstein at {ell}, quadratic local algebras at {places}")
    if p == 29:
        print(f"a={a}, c={c}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    example(29)
    example(31)
