"""Search an exact coefficient box for both signed coordinate ratios of a Fermat point."""

import argparse
from itertools import product
from math import gcd

from flint import fmpq_mat, fmpq_poly, fmpz, fmpz_poly


def power_image(h, p):
    """Monic polynomial of the p-th powered roots, counted with multiplicity."""
    f = fmpq_poly(h)
    x = fmpq_poly([0, 1])
    power = fmpq_poly([1])
    for digit in bin(p)[2:]:
        power = power**2 % f
        if digit == "1":
            power = x * power % f
    columns = []
    for _ in range(f.degree()):
        columns.append([power[i] for i in range(f.degree())])
        power = (x * power) % f
    return fmpq_mat(columns).charpoly()  # Transposing preserves the determinant.


def signature(f):
    return tuple((int(a.numerator), int(a.denominator)) for a in f.coeffs())


def find_pair(p, degree, height):
    """Return primitive minimal polynomials witnessing this degree, if present."""
    if not fmpz(p).is_prime() or p < 5 or not 1 <= degree < p - 1 or height < 1:
        raise ValueError(
            "Expected a prime p >= 5, a positive box, and 1 <= degree < p-1."
        )
    seen = {}
    for a in range(1, height + 1):
        for low in product(range(-height, height + 1), repeat=degree):
            if not low[0] or gcd(a, *low) != 1:
                continue
            h = fmpz_poly([*low, a])
            if not h(1) or h == fmpz_poly([1, -1, 1]):
                continue
            if h.factor()[1] != [(h, 1)]:
                continue
            f = power_image(h, p)
            key = signature(f)
            seen[key] = h
            other = signature((-1) ** degree * f(fmpq_poly([1, -1])))
            if other in seen:
                return h, seen[other]
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("max_degree", type=int)
    parser.add_argument("height", type=int)
    args = parser.parse_args()
    for d in range(1, args.max_degree + 1):
        result = find_pair(args.prime, d, args.height)
        print(d, result, flush=True)
        if result is not None:
            break
