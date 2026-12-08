"""Test simple critical disks at rational residue points in several line sections."""

from math import prod

import sympy as sp


def check(p, a, b, c, bound):
    x = sp.symbols("x")
    section = sp.Poly((b*x)**p + (c-a*x)**p - b**p, x)
    factors = sp.factor_list(section)[1]
    # Trivial factors have no discriminant contribution at the good primes.
    discriminant = prod(abs(int(f.discriminant())) for f, _ in factors)
    n = p - 1
    disks = 0
    for q in sp.primerange(5, bound):
        if (p*n*a*b*c) % q == 0:
            continue
        q2 = q*q
        required = 1
        for u in range(1, q):
            if (b*pow(u, n, q) - a) % q:
                continue
            delta = ((b*pow(u, n, q2) - a) % q2) // q
            deriv = (n*b*pow(u, n-1, q)) % q
            lift = u - q*((delta*pow(deriv, -1, q)) % q)
            num = (b*pow(a*lift+b, n, q2) - pow(c, p, q2)) % q2
            if num and num % q == 0:
                required *= q
                disks += 1
        assert discriminant % required == 0, (p, a, b, c, q, required)
    return disks


if __name__ == "__main__":
    total = sum(
        check(p, a, b, c, 400)
        for p in (11, 13, 17, 19, 23)
        for a, b, c in ((1, 1, 1), (2, 3, 5), (1, -2, 7), (3, 4, -1))
    )
    assert total > 0
    print(f"Verified contributions from {total} simple critical disks in 20 sections.")
