"""Check rational line sections of F_13 up to a coefficient bound using python-flint."""

import argparse
from itertools import combinations_with_replacement
from math import comb, gcd

from flint import fmpz_poly


def exceptional_reduction(line, p):
    residues = [v % p for v in line]
    nonzero = {v for v in residues if v}
    return len(nonzero) == 1 and residues.count(0) <= 1


def line_section(line, p):
    # Set Y=1 and eliminate Z. The omitted points with Y=0 are cusps.
    a, b, c = line
    if not c:
        a, b, c = b, c, a
    coeff = [-comb(p, i) * a**i * b ** (p - i) for i in range(p + 1)]
    coeff[0] += c**p
    coeff[p] += c**p
    return fmpz_poly(coeff)


def check(bound, use_sieve):
    p = 13
    total = factored = 0
    hits = []
    for line in combinations_with_replacement(range(-bound, bound + 1), 3):
        if gcd(*line) != 1 or line > tuple(-v for v in reversed(line)):
            continue
        total += 1
        if use_sieve and not exceptional_reduction(line, p):
            continue
        factored += 1
        for factor, _ in line_section(line, p).factor()[1]:
            if factor.degree() in (4, 5):
                hits.append((line, factor))
    print(f"Coefficient bound {bound}, primitive line classes {total}, factored {factored}")
    print(f"Factors of degree four or five: {len(hits)}")
    for line, factor in hits:
        print(line, factor)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--without-sieve", action="store_true")
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("bound must be positive")
    check(args.bound, not args.without_sieve)
