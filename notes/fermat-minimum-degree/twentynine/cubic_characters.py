"""Test the two cubic Frobenius orbits with the uniform quadratic characters."""

import argparse
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from math import isqrt

import selmer_sieve as sieve
from uniform_units import log_values, project_digits, ranks


def cubic_test(prime, audit_offsets=False):
    sieve.P = prime
    sieve.G = prime // 2
    for f in (
        sieve.simple_columns,
        sieve.columns,
        sieve.effective_count,
        sieve.places,
        sieve.permutation_orbit,
        sieve.offset,
    ):
        f.cache_clear()
    values = log_values(prime)

    @cache
    def project(v):
        return project_digits(v, values, 5)

    if audit_offsets:
        from cubic_period import projection_norms, symbols

        for pt in sieve.places(3):
            x0 = pt[1][0]
            assert x0 in (2, 3)
            for digit in range(8):
                predicted = 0
                for block, norm in enumerate(projection_norms(prime % 14, x0, digit)):
                    a, u, b, v, w = symbols(norm, prime)
                    predicted |= (a | b << 1 | u << 2 | v << 3 | w << 4) << (
                        block * 5
                    )
                assert predicted == project(sieve.offset(pt, digit)), (prime, pt, digit)

    with redirect_stdout(StringIO()):
        survivors = sieve.check(3, project=project)
    if all(ranks(prime)):
        assert all(len(d) == 1 and d[0][0][0] == 3 for d in survivors)
    return not survivors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=550)
    parser.add_argument(
        "--audit-offsets-through",
        type=int,
        default=0,
        help="compare all 240 symbol bits per exponent to the independent 2-adic squareclass calculation",
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    failures, tested = [], 0
    for p in range(11, args.through + 1, 2):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        tested += 1
        if not cubic_test(p, p <= args.audit_offsets_through):
            failures.append(p)
    print(
        f"{tested - len(failures)} of {tested} primes have every cubic disk classified."
    )
    print("Remaining exponents", failures)
