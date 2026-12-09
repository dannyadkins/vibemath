"""Test all pairs of roots of unity at one prime using a polynomial modulo q squared."""

import argparse
from collections import Counter
from math import lcm

from critical_index import X, residual
from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly, nmod_poly


def third_digit(q):
    """A nontrivial depth-three contact requires a root of the returned gcd."""
    if q < 5 or not fmpz(q).is_prime():
        raise ValueError("Expected a prime at least five.")
    u = residual(q)(-X) if q >= 11 else fmpz_poly([1])
    field_poly = nmod_poly(u.coeffs(), q)
    if u.degree() == 0:
        return field_poly
    modulus = q * q
    lift = nmod_poly(u.coeffs(), modulus)
    x = nmod_poly([0, 1], modulus)
    v = lift.compose_mod(pow(x, q, lift), lift)
    assert all(int(c) % q == 0 for c in v)
    correction = nmod_poly([int(c) // q for c in v], q)
    if q <= 37:
        exact = u(X**q) % u
        assert v == nmod_poly(exact.coeffs(), modulus)
        assert (exact // q) * q == exact
        assert correction == nmod_poly((exact // q).coeffs(), q)
    return field_poly.gcd(correction)


def multiplicative_order(a, phi, size):
    n = size - 1
    for prime, _ in fmpz(n).factor():
        ell = int(prime)
        while n % ell == 0 and pow(a, n // ell, phi) == 1:
            n //= ell
    return n


def exact_depths(g, q):
    """Check each candidate orbit by lifting both residue roots of unity."""
    out = []
    for h, _ in g.factor()[1]:
        degree = h.degree()
        size = q**degree
        coeffs = [int(c) for c in h.coeffs()]
        residue_ring = fmpz_mod_poly_ctx(q)
        phi = residue_ring(coeffs)
        assert phi.is_irreducible()
        x = residue_ring.gen() % phi

        period = lcm(
            multiplicative_order(x, phi, size),
            multiplicative_order(x + 1, phi, size),
        )
        precision = 4
        while True:
            lift = fmpz_mod_poly_ctx(q**precision)
            defining = lift(coeffs)
            t = lift.gen() % defining
            exponent = size ** ((precision - 2) // degree + 1)
            z = pow(t, exponent, defining)
            eta = pow(t + 1, exponent, defining)
            assert pow(z, period, defining) == pow(eta, period, defining) == 1
            delta = 1 + z - eta
            if delta:
                depth = 0
                digits = [int(c) for c in delta.coeffs()]
                while all(c % q == 0 for c in digits):
                    digits = [c // q for c in digits]
                    depth += 1
                break
            precision *= 2
        out.append((degree, depth, period))
    return sorted(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=1999)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    counts = Counter()
    exceptions = []
    for q in range(5, args.limit + 1, 2):
        if fmpz(q).is_prime():
            g = third_digit(q)
            counts[g.degree()] += 1
            if g.degree():
                orbits = exact_depths(g, q)
                exceptions.append((q, orbits))
                print("exceptional orbits", q, orbits, flush=True)
    expected = {1063: [(3, 3, 2262066)] * 2, 1721: [(3, 3, 5927126)] * 2}
    assert {q: v for q, v in exceptions if q <= 2000} == {
        q: v for q, v in expected.items() if q <= args.limit
    }
    print("gcd degree counts", dict(counts), "candidates", exceptions, flush=True)
