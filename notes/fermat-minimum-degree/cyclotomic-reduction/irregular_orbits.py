"""Test permutation symmetry of Fermat reductions using the surviving odd characters."""

import argparse
from functools import cache

from flint import fmpq, fmpz, fmpz_mod_poly_ctx, nmod_mat, nmod_poly


def monic(f):
    return f * pow(int(f.leading_coefficient()), -1, int(f.modulus()))


def key(f):
    return tuple(map(int, f.coeffs()))


def reciprocal(f):
    return monic(f.reverse(degree=f.degree()))


@cache
def bernoulli_numerator(index):
    return int(fmpq.bernoulli(index).numerator)


def section(p):
    return nmod_poly([0] + [-pow(i, -1, p) for i in range(1, p)], p)


def factor_data(p):
    x = nmod_poly([0, 1], p)
    poly = section(p)
    factors = {key(h): (h, m) for h, m in poly.factor()[1]}
    if p in (37, 67, 293):
        field = fmpz_mod_poly_ctx(p)
        product = field.one()
        for coefficients, (_, multiplicity) in factors.items():
            factor = field(list(coefficients))
            assert factor.is_irreducible()
            product *= factor**multiplicity
        assert product == field(list(key(poly)))
        standard = x * (x - 1) * (x**2 - x + 1) ** (1 if p % 6 == 5 else 2)
        residual, remainder = divmod(poly, standard)
        assert not remainder and residual.gcd(standard).degree() == 0
        half_degree = {37: 15, 67: 30, 293: 144}[p]
        assert (
            sorted((h.degree(), m) for h, m in factors.values() if not residual % h)
            == [(half_degree, 1)] * 2
        )
    assert factors.pop(key(x))[1] == factors.pop(key(x - 1))[1] == 1
    pairs = []
    unseen = set(factors)
    while unseen:
        k = min(unseen)
        unseen.remove(k)
        h, m = factors[k]
        other = key(monic(h(1 - x)))
        assert factors[other][1] == m
        if other != k:
            unseen.remove(other)
            pairs.append(h)
    standard = x * x - x + 1
    unseen = {k for k, (h, _) in factors.items() if standard % h}
    groups = []
    while unseen:
        pending = [min(unseen)]
        orbit = set(pending)
        while pending:
            h, m = factors[pending.pop()]
            for other in (key(monic(h(1 - x))), key(reciprocal(h))):
                assert factors[other][1] == m and other in unseen
                if other not in orbit:
                    orbit.add(other)
                    pending.append(other)
        unseen -= orbit
        groups.append((len(orbit) * h.degree(), m))
    return pairs, sorted(groups)


def power_traces(h, n):
    """Trace of X^j in F_p[X]/h for 0 <= j <= n by its reciprocal logarithmic derivative."""
    p = int(h.modulus())
    x = nmod_poly([0, 1], p)
    rev = h.reverse(degree=h.degree())
    series = h.degree() - x * rev.derivative() * rev.inverse_series_trunc(n + 1)
    return [int(series[j]) for j in range(n + 1)]


def certificate(p):
    pairs, groups = factor_data(p)
    cols = len(pairs)
    if not cols:
        return [], groups
    n = min(p - 2, 4 * cols + 15)
    while True:
        traces = [power_traces(h, n) for h in pairs]
        x = nmod_poly([0, 1], p)
        moment = x
        rows, used = [], []
        for j in range(2, n + 1):
            moment = x * (1 - x) * moment.derivative()
            if j % 2 == 0 or bernoulli_numerator(p - j) % p == 0:
                continue
            weights = key(moment)
            row = [sum(v * t for v, t in zip(weights, s)) % p for s in traces]
            if nmod_mat(rows + [row], p).rank() > len(rows):
                rows.append(row)
                used.append(j)
                if len(used) == cols:
                    assert nmod_mat(rows, p).det()
                    return used, groups
        if n == p - 2:
            raise AssertionError((p, cols, len(rows), used))
        n = min(p - 2, 2 * n)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", nargs="?", type=int, default=1013)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    results = []
    for p in range(11, args.bound + 1, 2):
        if fmpz(p).is_prime():
            used, groups = certificate(p)
            results.append((p, used, groups))
    single = [
        p
        for p, _, groups in results
        if len(groups) == 1 and groups[0] == (p - (5 if p % 6 == 5 else 7), 1)
    ]
    if args.bound == 1013:
        assert len(results) == 166
        assert single == [11, 13, 19, 23, 29, 37, 67, 139, 181, 293]
        assert max(len(js) for _, js, _ in results) == 16
        assert max(max(js, default=0) for _, js, _ in results) == 33
    print(
        "Primes checked:",
        len(results),
        "largest matrix:",
        max(len(js) for _, js, _ in results),
        "largest moment:",
        max(max(js, default=0) for _, js, _ in results),
    )
    print("Single full nonstandard orbit:", single)
    for p, js, groups in results:
        if p in (37, 59, 67, 293):
            print(p, js, groups)
