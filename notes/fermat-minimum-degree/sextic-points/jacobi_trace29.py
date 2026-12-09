"""Exact traces for all 27 cyclic Fermat quotients at large split primes, using python-flint."""

import argparse
from math import isqrt

from flint import fmpz, fmpz_mod_poly_ctx


def factorials_at_multiples(m, q):
    """Return (a*m)! mod q for 0 <= a <= 28 by block multipoint evaluation."""
    block = isqrt(28 * m)
    Z = fmpz_mod_poly_ctx(q)
    x = Z.gen()

    def block_product(lo, hi):
        if hi - lo == 1:
            return x + lo
        mid = (lo + hi) // 2
        return block_product(lo, mid) * block_product(mid, hi)

    P = block_product(1, block + 1)
    blocks = P.multipoint_evaluate([i * block for i in range(28 * m // block)])
    prefix = [1]
    for value in blocks:
        prefix.append(prefix[-1] * int(value) % q)
    result = []
    for a in range(29):
        index = a * m
        whole, tail = divmod(index, block)
        value = prefix[whole]
        for j in range(1, tail + 1):
            value = value * (whole * block + j) % q
        result.append(value)
    return result


def traces(q):
    if q <= 56**2 or q % 29 != 1 or not fmpz(q).is_prime():
        raise ValueError("Requires a prime q > 3136 congruent to one modulo 29.")
    facts = factorials_at_multiples((q - 1) // 29, q)
    inverse = [pow(f, -1, q) for f in facts]
    result = {}
    for r in range(1, 28):
        residue = 0
        for i in range(1, 29):
            b = r * i % 29
            k = 29 - i
            if k <= b:
                residue += facts[b] * inverse[k] * inverse[b - k]
        trace = (residue + q // 2) % q - q // 2
        assert trace * trace <= 28**2 * q
        result[r] = trace
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    args = parser.parse_args()
    print(traces(args.q))
