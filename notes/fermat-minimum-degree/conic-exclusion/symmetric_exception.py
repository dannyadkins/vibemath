"""Verify rational-root exclusions for fixed and moving symmetric Fermat conics."""

import json
from functools import cache
from math import factorial, isqrt, lcm
from pathlib import Path

from flint import ctx, fmpq, fmpq_poly, fmpq_series, fmpz_mpoly_ctx, fmpz_poly

CUTOFF = 1_250_000
PRECISION = 17


@cache
def coefficient(r, alpha=0):
    """Coefficient of c^(m-r) in the p-th power sum divided by p, m=(p-2)/3."""
    t = fmpq_poly([0, 1])
    ell = (t - 2) / 3 - r
    b = fmpq(1, 6) + alpha*t
    result = fmpq_poly([])
    for j in range((3*r + 2)//2 + 1):
        i = 3*r + 2 - 2*j
        term = (-b)**j / (factorial(i) * factorial(j))
        for h in range(1, i+j):
            term *= ell + h
        result += term
    return result


def implicit_series():
    ctx.cap = PRECISION
    t = fmpq_series([0, 1])
    terms = [
        6**(r+1) * t**(r-1) * fmpq_series(coefficient(r))
        for r in range(1, PRECISION + 1)
    ]
    assert coefficient(0) == fmpq_poly([0, fmpq(1, 6)])
    assert -36 * coefficient(1)[0] == fmpq(1, 45)
    value = fmpq_series([fmpq(1, 45)])
    for _ in range(PRECISION):
        inverse = 1 / value
        new = fmpq_series([])
        for term in reversed(terms):
            new = term + inverse * new
        value = -new
    residual = value + sum(term / value**j for j, term in enumerate(terms))
    assert all(residual[i] == 0 for i in range(PRECISION))
    return value


def large_primes(value):
    # The two rows are integer relations among these 28 monomials at the branch.
    pairs = [(i, j) for j in range(4) for i in range(13-4*j)]
    rows = json.loads(Path(__file__).with_name("symmetric_relations.json").read_text())
    assert len(rows) == 2 and all(len(row) == len(pairs) for row in rows)
    t = fmpq_series([0, 1])
    ring = fmpz_mpoly_ctx.get(["T", "M"])
    T, M = ring.gens()
    polynomials = []
    for row in rows:
        test = sum(a*t**i*value**j for a, (i, j) in zip(row, pairs))
        assert all(test[h] == 0 for h in range(PRECISION))
        bound = sum(abs(a)*300**j*CUTOFF**(i+4*j) for a, (i, j) in zip(row, pairs))
        assert max(i+4*j for i, j in pairs) < PRECISION and bound < CUTOFF**PRECISION
        polynomials.append(sum(a*T**i*M**j for a, (i, j) in zip(row, pairs)))
    res = polynomials[0].resultant(polynomials[1], 1)
    assert res.degrees() == (36, 0)
    uni = fmpz_poly([res[i, 0] for i in range(37)])
    assert uni.roots() == [(0, 17)]
    print("Two integral relations have contact at least 17; resultant has only integer root 0.")


def small_primes(value):
    prime = bytearray([1]) * CUTOFF
    prime[:2] = bytes(2)
    for q in range(2, isqrt(CUTOFF-1) + 1):
        if prime[q]:
            prime[q*q::q] = bytes(len(prime[q*q::q]))
    # For p>61 terms of order >=9 vanish, including the last coefficient.
    # The exceptional p-denominator in that coefficient costs one extra digit.
    coeffs = [value[i] for i in range(9)]
    den = lcm(*(int(a.q) for a in coeffs))
    nums = [int(den*a) for a in coeffs]
    c = fmpq_poly([0, 1])
    exact = 0
    lifted = 0
    for p in range(11, CUTOFF, 6):
        if not prime[p]:
            continue
        if p <= 61:
            a, b, z = fmpq_poly([3]), fmpq_poly([1]), fmpq_poly([fmpq(2, 3)])
            for _ in range(3, p+1):
                a, b, z = b, z, z - b/6 + c*a
            assert not z.roots()
            exact += 1
        else:
            modulus = p**9
            acc = 0
            for n in reversed(nums):
                acc = (acc*p + n) % modulus
            residue = acc * pow(den, -1, modulus) % modulus
            assert min(residue, modulus-residue) > 300*p**4
            lifted += 1
    print("Rational-root tests:", exact, "exact and", lifted, "by congruence modulo p^9.")


def fifth_moving_digit():
    ctx.cap = 6
    t = fmpq_series([0, 1])
    X = fmpq_poly([0, 1])
    samples = []
    for alpha in range(6):
        a = fmpq(1, 6) - alpha
        rows = [(a*t)**(r-1)*fmpq_series(coefficient(r, alpha)) for r in range(1, 7)]
        assert coefficient(0, alpha) == a*X
        v = fmpq_series([fmpq(1, 1620)])
        for _ in range(6):
            inverse = 1 / v
            new = fmpq_series([])
            for row in reversed(rows):
                new = row + inverse*new
            v = -new
        residual = v + sum(row / v**j for j, row in enumerate(rows))
        assert all(residual[i] == 0 for i in range(6))
        samples.append([v[j] for j in range(6)])
    digits = []
    for order in range(6):
        digit = fmpq_poly([])
        for alpha in range(order + 1):
            basis = fmpq_poly([samples[alpha][order]])
            for j in range(order + 1):
                if j != alpha:
                    basis *= (X-j)/(alpha-j)
            digit += basis
        assert all(digit(alpha) == values[order] for alpha, values in enumerate(samples))
        digits.append(digit)
    cubic, rem = divmod(digits[5], (6*X-1)**2)
    assert not rem and cubic.degree() == 3 and not cubic.roots()
    den = lcm(*(int(c.q) for digit in digits[:5] for c in digit.coeffs()))
    norms = sum(abs(c) for digit in digits[:5] for c in digit.coeffs())
    arch_bound = 6**4 * den * (160 + norms)
    cubic_bound = sum(abs(c) for c in cubic.numer().coeffs())
    cutoff = 10**30
    assert max(arch_bound, cubic_bound, cubic.denom(), den, 61) < cutoff
    print("The moving fifth digit has the unique rational zero 1/6; K = 10^30 suffices.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    branch = implicit_series()
    large_primes(branch)
    small_primes(branch)
    fifth_moving_digit()
