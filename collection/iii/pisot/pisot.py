"""Minimal polynomial of the degree-d unit in Theorem 1. Python 3.9+."""
from math import isqrt
from sys import argv


def polynomial(d, b):
    """Return the cutoff and the nonzero coefficients, indexed by exponent."""
    if d < 2 or b < 1:
        raise ValueError("Use a degree of at least 2 and a positive height parameter.")
    cap = min(d, 1 << min(b, d.bit_length()))
    ell, factorial = 0, 1
    while ell < d // 2 and (2 * ell + 5) * (ell + 1) * factorial <= cap:
        ell += 1
        factorial *= ell
    coefficients = {d: 1, d - 1: -(2 * ell + 3) * factorial, 0: 1}
    modulus = 1
    block = [0] * max(1, 2 * ell - 1)
    for p in range(2, ell + 1):
        if any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            continue
        k, t = divmod(d - 1, p - 1)
        r = t + 1
        target = [0] * len(block)
        target[p - 1] -= 1
        target[r] += k - 1
        target[r + p - 1] -= k
        inverse = pow(modulus, -1, p)
        for j, value in enumerate(target):
            block[j] += modulus * (((value - block[j]) * inverse) % p)
        modulus *= p
    coefficients.update({i: c for i, c in enumerate(block) if c})
    return ell, coefficients


if __name__ == "__main__":
    if len(argv) != 3:
        raise SystemExit("Usage: python3 pisot.py DEGREE HEIGHT_PARAMETER")
    cutoff, terms = polynomial(int(argv[1]), int(argv[2]))
    print("Cutoff", cutoff)
    print("Exponent   Coefficient")
    for exponent in sorted(terms, reverse=True):
        print(f"{exponent:8d}   {terms[exponent]}")
