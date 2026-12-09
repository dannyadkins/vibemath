"""Test the two cubic Frobenius orbits with the uniform quadratic characters."""

import argparse
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from math import isqrt

import selmer_sieve as sieve
from uniform_units import generators, ranks


def cubic_test(prime):
    sieve.P = prime
    g = sieve.G = prime // 2
    for f in (
        sieve.simple_columns,
        sieve.columns,
        sieve.effective_count,
        sieve.places,
        sieve.permutation_orbit,
        sieve.offset,
    ):
        f.cache_clear()
    terms = list(generators(prime))
    values = [0] * (g + 1)
    for j in range(g, 0, -1):
        raw = sum(
            (sum(j <= hi and j % k == a for hi, k, a in mask) % 2) << i
            for i, mask in enumerate(terms)
        )
        values[j] = raw ^ (values[2 * j] if 2 * j <= g else 0)
        for h, k in enumerate((1, 3, 5), 2):
            assert (values[j] >> h) & 1 == int((prime - 2 * j) % k == 0)

    @cache
    def project(v):
        z = 0
        while v:
            low = v & -v
            block, index = divmod(low.bit_length() - 1, g)
            z ^= values[index + 1] << (len(terms) * block)
            v ^= low
        return z

    with redirect_stdout(StringIO()):
        survivors = sieve.check(3, project=project)
    if all(ranks(prime)):
        assert all(len(d) == 1 and d[0][0][0] == 3 for d in survivors)
    return not survivors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=550)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    failures, tested = [], 0
    for p in range(11, args.through + 1, 2):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        tested += 1
        if not cubic_test(p):
            failures.append(p)
    print(
        f"{tested - len(failures)} of {tested} primes have every cubic disk classified."
    )
    print("Remaining exponents", failures)
