"""Certify small-degree factors of the Cauchy–Mirimanoff invariant (python-flint)."""

import argparse
from functools import lru_cache
from itertools import product
from math import gcd

from check_factor_degrees import invariant_coefficients
from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly
from invariant_newton import admissible_constant, contact_index, valuation
from quartic_cluster import exclude_3465

BOUND = 10**22
DEPTH = 55


@lru_cache(None)
def ring(modulus):
    return fmpz_mod_poly_ctx(modulus)


def seed(x, offset):
    if offset == 1:
        return (0 * x, 0 * x + 7, 13 * (x + 2))
    assert offset == 5
    return (0 * x + 5, 11 * (x + 1), 17 * (x * x + 5 * x + 1))


@lru_cache(None)
def norm_weights(degree):
    """Weights of c_i c_j in Res_J(g(J), u J^2 + v J + w)."""
    y = fmpz_poly([0, 1])
    u, v, w = y, -2 * y * y - 6 * y, (y - 1) ** 3
    traces = [fmpz_poly([2]), -v]
    while len(traces) <= degree:
        traces.append(-v * traces[-1] - u * w * traces[-2])
    return [
        (i, j, w**i * u ** (degree - j) * (traces[j - i] if i != j else 1))
        for j in range(degree + 1)
        for i in range(j + 1)
    ]


class Recurrence:
    """Evaluate the three-term recurrence at an exponentially large index."""

    def __init__(self, coefficients, modulus, offset):
        Z = ring(modulus)
        self.x = x = Z.gen()
        g = Z(list(coefficients))
        d = g.degree()
        P = sum(
            (w * (coefficients[i] * coefficients[j]) for i, j, w in norm_weights(d)),
            fmpz_poly([]),
        )
        self.annihilator = Z(P)
        assert self.annihilator.degree() == 3 * d and self.annihilator.is_monic()
        c1, c2 = (2 * x + 3) % g, (6 * x - x * x - 3) % g
        values = [f % g for f in seed(x, offset)]
        while len(values) < 3 * d:
            values.append((values[-3] + c2 * values[-2] + c1 * values[-1]) % g)
        self.weights = [[int(f[j]) for f in values] for j in range(d)]
        self.modulus = modulus

    def value(self, r):
        c = [int(n) for n in self.x.pow_mod(r, self.annihilator).coeffs()]
        return tuple(
            sum(n * v for n, v in zip(c, row)) % self.modulus for row in self.weights
        )


@lru_cache(None)
def period(coefficients):
    """Order of the shift in the cubic algebra over F_3[J]/g."""
    Z = ring(3)
    x, g = Z.gen(), Z(list(coefficients))
    c1, c2 = (2 * x + 3) % g, (6 * x - x * x - 3) % g
    start = (Z(1), Z(0), Z(0))
    a, b, c = start
    n = 0
    while True:
        n += 1
        a, b, c = c, (a + c * c2) % g, (b + c * c1) % g
        if (a, b, c) == start:
            return n


@lru_cache(None)
def primary_blocks(coefficients):
    Z = ring(3)
    g = Z(list(coefficients))
    out = []
    for factor, mult in g.factor()[1]:
        h = factor**mult
        k = g // h
        idem = (k * k.inverse_mod(h)) % g
        out.append(
            (
                period(tuple(int(x) for x in h.coeffs())),
                tuple(int(x) for x in idem.coeffs()),
            )
        )
    return tuple(out)


@lru_cache(24000)
def projected_nonzero(coefficients, precision, n, idem):
    modulus = 3**precision
    Z = ring(modulus)
    g = Z(list(coefficients))
    projection = Z(list(idem)).pow_mod(3 ** (precision - 1), g)
    val = Z(list(Recurrence(coefficients, modulus, 1).value(n)))
    return not (val * projection % g).is_zero()


def excludes_return(coefficients, e, r, M):
    """Test U_(base*m)/(3*m) on each returning primary component."""
    if e == 1:
        return False
    for base, idem in primary_blocks(tuple(c % 3 for c in coefficients)):
        assert M % (base * 3 ** (e - 1)) == 0
        if r % base:
            continue
        period_m = 3 ** (e - 1)
        m = (r // base) % period_m or period_m
        unit = m
        precision = e
        while unit % 3 == 0:
            unit //= 3
            precision += 1
        if projected_nonzero(
            tuple(c % 3**e for c in coefficients), precision, base * m, idem
        ):
            return True
    return False


def initial_classes(d, b, offset):
    Z = ring(3)
    x = Z.gen()
    states = []
    exceptional = {3}
    full_contact = offset == 1 and b % 3 == 0 and contact_index(3, valuation(b, 3)) == d
    for a in product(range(3), repeat=d - 1):
        if full_contact and any(a):
            continue
        coefficients = (b % 3, *a, 1)
        M = period(coefficients)
        exceptional.update(int(q) for q, _ in fmpz(M).factor())
        g = Z(list(coefficients))
        c1, c2 = (2 * x + 3) % g, (6 * x - x * x - 3) % g
        f, h, k = (v % g for v in seed(x, offset))
        for r in range(M):
            if (
                f.is_zero()
                and gcd(6 * r + offset, 3 * M) == 1
                and (offset == 5 or r % gcd(b, M) == 0)
            ):
                states.append((a, r, M))
            f, h, k = h, k, (f + c2 * h + c1 * k) % g
    return states, exceptional


def lifts(a, r, M, e, b, offset, digits):
    mod = 3**e
    precision = 3 * mod
    old = Recurrence((b, *a, 1), precision, offset)
    val = old.value(r)
    assert all(x % mod == 0 for x in val)
    if e >= 2:

        def digit_difference(v):
            assert all((u - w) % mod == 0 for u, w in zip(v, val, strict=True))
            return tuple((u - w) // mod for u, w in zip(v, val, strict=True))

        exp_col = digit_difference(old.value(r + M))
        cols = []
        for j in range(len(a)):
            aa = list(a)
            aa[j] += mod
            cols.append(
                digit_difference(Recurrence((b, *aa, 1), precision, offset).value(r))
            )
    for k in digits:
        aa = tuple(v + mod * i for v, i in zip(a, k, strict=True))
        if e == 1:
            new = Recurrence((b, *aa, 1), precision, offset)
        else:
            const = [
                u // mod + sum(v * col[j] for v, col in zip(k, cols, strict=True))
                for j, u in enumerate(val)
            ]
        for l in range(3):
            rr = r + l * M
            if rr > BOUND or (offset == 1 and rr % gcd(b, 3 * M) != 0):
                continue
            if e == 1:
                ok = not any(new.value(rr))
            else:
                ok = all(
                    (w + l * z) % 3 == 0 for w, z in zip(const, exp_col, strict=True)
                )
            if ok:
                yield aa, rr, 3 * M


def candidate_primes(d, b, offset):
    if (offset, d, b) == (1, 4, 3465):
        exclude_3465(BOUND)
        return set()
    states, candidates = initial_classes(d, b, offset)
    digits = list(product(range(3), repeat=d - 1))
    for e in range(1, DEPTH):
        new = []
        for a, r, M in states:
            if offset == 1 and excludes_return((b, *a, 1), e, r, M):
                continue
            for aa, rr, period_next in lifts(a, r, M, e, b, offset, digits):
                if period_next > BOUND and rr < 1000:
                    candidates.add(6 * rr + offset)
                else:
                    new.append((aa, rr, period_next))
        states = new
        if not states:
            break
    assert not states, (d, b, offset, len(states))
    return {p for p in candidates if p >= 11 and p % 6 == offset and fmpz(p).is_prime()}


def exact_exponents(candidates, d):
    actual = set()
    for p in sorted(candidates):
        T = fmpz_poly(invariant_coefficients(p))
        content, factors = T.factor()
        assert content == 1
        check_product = fmpz_poly([1])
        for f, m in factors:
            check_product *= f**m
            if f.degree() == d:
                actual.add(p)
        assert check_product == T
    return actual


def check(offset, d):
    # The constant-term bound follows from the Newton polygon in the manuscript.
    limit = 1 if offset == 5 else {2: 420, 3: 4620, 4: 180180}[d]
    candidates = set()
    for b in range(1, limit + 1):
        if limit % b == 0 and admissible_constant(b, d):
            candidates.update(candidate_primes(d, b, offset))
    actual = exact_exponents(candidates, d)
    expected = {
        (5, 2): {17},
        (5, 3): {23},
        (5, 4): {29},
        (1, 2): {19},
        (1, 3): set(),
        (1, 4): {31},
    }
    assert actual == expected[offset, d], (offset, d, actual)
    print(f"p = {offset} mod 6, invariant degree {d}: {sorted(actual)}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("offset", type=int, choices=[1, 5])
    parser.add_argument("degree", type=int, choices=[2, 3, 4])
    args = parser.parse_args()
    check(args.offset, args.degree)
