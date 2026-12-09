"""Verify virtual units and test their Hilbert symbols on symmetric powers."""

import argparse
from collections import Counter
from functools import cache
import json
from math import gcd, lcm
from pathlib import Path

from flint import fmpz, fmpz_poly, nmod_poly
import selmer_sieve as sieve


def verify_factor(f, terms, forbidden):
    """Return the polynomial and the prime ideals where its valuation is odd."""
    coefficients = [0] * (max(i for i, _ in terms) + 1)
    for i, c in terms:
        coefficients[i] += c
    z = fmpz_poly(coefficients)
    norm = int(f.resultant(z))
    assert norm > 0 and gcd(norm, forbidden) == 1
    support = []
    for prime, exponent in fmpz(norm).factor():
        q = int(prime)
        root = nmod_poly(coefficients, q).gcd(nmod_poly(list(map(int, f.coeffs())), q))
        assert root.degree() >= 1
        if root.degree() == 1:
            valuations = [(root, int(exponent))]
        else:
            irreducibles = [h for h, _ in root.factor()[1]]
            if len(irreducibles) == 1:
                h = irreducibles[0]
                assert exponent % h.degree() == 0
                valuations = [(h, int(exponent) // h.degree())]
            else:
                # Every residue prime divides at least once. Equality of
                # total degrees with the norm valuation forces each to divide once.
                assert sum(h.degree() for h in irreducibles) == exponent
                valuations = [(h, 1) for h in irreducibles]
        for h, valuation in valuations:
            if valuation % 2:
                support.append((q, tuple(map(int, h.coeffs()))))
    return z, support, norm


def hilbert_projection(p, relations):
    g = (p - 1) // 2
    x = fmpz_poly([0, 1])
    f = x**p - 2
    norms = 1
    verified_factors = [
        verify_factor(f, terms, 2 * p) for terms in relations["factors"]
    ]
    tests = []
    for indices in relations["products"]:
        assert indices and all(0 <= i < len(verified_factors) for i in indices)
        test = fmpz_poly([1])
        parity = Counter()
        for index in indices:
            factor, odd, norm = verified_factors[index]
            norms = lcm(norms, norm)
            parity.update(odd)
            test = (test * factor) % f
        assert all(v % 2 == 0 for v in parity.values())
        tests.append(test)
    assert tests[0] == x - 1
    columns = [0] * (g + 1)
    width = len(tests) + 1
    for j in range(1, g + 1):
        # All odd coefficients give the same squareclass at two. Move the
        # global representative off the finite supports of the test ideals.
        multiplier = -((-1) ** j)
        N = abs(1 + multiplier**p * 2 ** (p + 2 * j))
        while gcd(N, norms) != 1:
            multiplier += 2
            N = abs(1 + multiplier**p * 2 ** (p + 2 * j))
        a = pow(p, -1, 2 * j)
        b = (1 - p * a) // (2 * j)
        root = pow(2, a - b, N) * pow(-multiplier, -b, N) % N
        assert (
            pow(root, p, N) == 2 and (1 + 2 * multiplier * pow(root, 2 * j, N)) % N == 0
        )
        for k, test in enumerate(tests):
            value = 0
            for c in reversed(test.coeffs()):
                value = (value * root + int(c)) % N
            symbol = int(fmpz(value).jacobi(N))
            assert symbol in (-1, 1)
            columns[j] |= (symbol == -1) << k
        assert columns[j] & 1
        columns[j] |= ((p - 2 * j) % 3 == 0) << len(tests)
    for i in range(g // 2, 0, -1):
        columns[i] ^= columns[2 * i]

    @cache
    def project_block(value):
        digit = 0
        while value:
            low = value & -value
            digit ^= columns[low.bit_length()]
            value ^= low
        return digit

    def project(value):
        return sum(
            project_block((value >> (k * g)) % (1 << g)) << (k * width)
            for k in range(3)
        )

    return project


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = json.loads(Path(__file__).with_name("virtual_units.json").read_text())
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--prime", required=True, type=int, choices=tuple(map(int, data))
    )
    parser.add_argument("degrees", type=int, nargs="*")
    args = parser.parse_args()
    p = args.prime
    assert pow(2, p - 1, p * p) != 1
    sieve.P, sieve.G = p, (p - 1) // 2
    project = hilbert_projection(p, data[str(p)])
    verified = {37: 15, 41: 15, 43: 13, 47: 15, 53: 15, 59: 17}[p]
    for d in args.degrees or range(2, verified + 1):
        limit = 17 if p == 59 else 15
        if not 1 <= d <= limit or any(pow(2, n, p) == 1 for n in range(1, d + 1)):
            parser.error(f"Requires degree at most {limit} and less than ord_p(2)")
        out = sieve.check(d, project=project)
        if d <= verified:
            assert not out
