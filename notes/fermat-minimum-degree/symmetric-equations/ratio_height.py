"""Height obstructions for individual primitive signed coordinate-ratio polynomials."""

from math import prod

from flint import fmpz, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])
PHI6 = X**2 - X + 1


def regular(p):
    """Kummer's criterion using the coefficients B_i/i! in F_p."""
    assert p >= 5 and fmpz(p).is_prime()
    # (p-2)! = 1 mod p by Wilson; recover all inverse factorials downwards.
    inverse = 1
    coefficients = [0] * (p - 2)
    for k in range(p - 2, 0, -1):
        coefficients[k - 1] = inverse
        inverse = inverse * k % p
    bernoulli = nmod_poly(coefficients, p).inverse_series_trunc(p - 2)
    return all(bernoulli[i] for i in range(2, p - 2, 2))


def split_primes(p, d):
    """Primes q = kp+1 satisfying (k+1)d < p-1."""
    return [k * p + 1 for k in range(2, (p - 2) // d, 2) if fmpz(k * p + 1).is_prime()]


def check_even_degree(p, d, modulus):
    """Exhaust the unique centered lifts up to (M-1)/2, using a norm filter."""
    assert d >= 4 and d % 2 == 0
    half = (modulus - 1) // 2
    template = (PHI6 ** (d // 2)).coeffs()
    tested = 0
    for a in range(1, half + 1):
        h = fmpz_poly([(a * int(u) + half) % modulus - half for u in template])
        if h.content() != 1 or h(1) == 0 or h % PHI6 == 0:
            continue
        tested += 1
        norm = abs(h.resultant(X**p - 1))
        if norm.root(p) ** p != norm:
            continue
        # A reducible polynomial cannot be the primitive minimal polynomial.
        unit, factors = h.factor()
        assert unit == 1 and factors != [(h, 1)], (p, d, h)
    return tested


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert all(regular(p) for p in (11, 29, 41, 89, 139, 181, 65537))
    assert not any(regular(p) for p in (37, 59, 67, 691))
    for d in range(2, 24):
        primes = split_primes(29, d)
        m = 29 * prod(primes)
        assert all((1 + (q - 1) // 29) * d < 28 for q in primes)
        bound = (m + 1) // 2 if d % 2 == 0 else m
        tested = check_even_degree(29, d, m) if d % 2 == 0 and d > 2 else 0
        print("p=29", "degree", d, "height at least", bound, "norms checked", tested)
    for p in (29, 41, 89, 139, 181, 1009, 65537):
        assert regular(p)
        primes = split_primes(p, 2)
        m = p * prod(primes)
        h = (m + 1) // 2
        decimal_exponent = (h.bit_length() - 1) * 30103 // 100000
        while 10**decimal_exponent > h:
            decimal_exponent -= 1
        while 10 ** (decimal_exponent + 1) <= h:
            decimal_exponent += 1
        print(
            "quadratic",
            p,
            "auxiliary primes",
            len(primes),
            "height >= 10^",
            decimal_exponent,
        )
