"""Binary criterion for standard quadratic divisors, with an optional full-disk replay."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from math import isqrt


def two_tests(p):
    """Return the mixed cusp, double cusp, and torus deep rank tests for p = 5 mod 6."""
    if p < 11 or p % 6 != 5:
        raise ValueError("Requires p >= 11 and p = 5 mod 6.")
    g = p // 2
    # F_2^2 uses bit 0 for lambda-1 and bit 1 for 1+lambda^3.
    c1, deep_torus = 0, 0
    n, residue = g, 1
    while n:
        c1 ^= 1 | ((residue == 1) << 1)
        # j = 2^t k; k = residue (mod 3) is equivalent to j = 1 (mod 3).
        number = (n + 3 - residue) // 3
        deep_torus ^= (n & 1) | ((number & 1) << 1)
        n //= 2
        residue = 3 - residue
    c2 = c1 ^ 3
    return c1 != 1, c2 != 0, deep_torus != 0


def replay(p, tests):
    import selmer_sieve as sieve

    sieve.P = p
    sieve.G = g = p // 2
    # The original verifier caches jets by orbit and uses one exponent per run.
    for function in (
        sieve.simple_columns,
        sieve.columns,
        sieve.effective_count,
        sieve.places,
        sieve.divisors,
        sieve.permutation_orbit,
    ):
        if hasattr(function, "cache_clear"):
            function.cache_clear()
    columns = [0] + [1 | ((j % 3 == 1) << 1) for j in range(1, g + 1)]
    for i in range(g // 2, 0, -1):
        columns[i] ^= columns[2 * i]

    def project(value):
        result = 0
        while value:
            bit = value & -value
            block, offset = divmod(bit.bit_length() - 1, g)
            result ^= columns[offset + 1] << (2 * block)
            value ^= bit
        return result

    with redirect_stdout(StringIO()):
        survivors = sieve.check(2, project=project)
    types = [
        sum(len(d) == 2 for d in survivors),
        sum(len(d) == 1 and d[0][1] == 2 for d in survivors),
        sum(d[0][0][0] == 2 for d in survivors),
    ]
    assert types == [m * (not ok) for m, ok in zip((3, 3, 1), tests)], (p, tests, types)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=400)
    parser.add_argument(
        "--replay", action="store_true", help="compare with all seven disk calculations"
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tested, accepted = 0, 0
    for p in range(11, args.through + 1, 6):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        tests = two_tests(p)
        g = p // 2
        if g.bit_length() % 2 == 0 and g.bit_count() % 2 == 1:
            assert all(tests)
        if args.replay:
            replay(p, tests)
        tested += 1
        accepted += all(tests)
    print(f"Binary rank conditions passed at {accepted} of {tested} primes tested.")
    print(
        "Class numbers and the non-Wieferich condition are separate arithmetic inputs."
    )
