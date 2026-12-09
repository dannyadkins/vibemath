"""Check forced discriminant divisors at moving critical ratios, prime by prime."""

from collections import Counter

from flint import arb, ctx, fmpz_poly, nmod_poly
from sympy import primerange

X = fmpz_poly([0, 1])


def reduce_poly(poly, modulus):
    return nmod_poly([int(c) % modulus for c in poly], modulus)


def primitive_factors(n, a, b, c):
    section = a * (1 + X) ** n + b * X**n + c
    removed = (X, 1 + X, 1 + X + X**2)
    return [f for f, _ in section.factor()[1] if f not in removed]


def at_factor(factor, t, phi, q):
    """Evaluate (t-1)^degree f(1/(t-1)) in the residue field."""
    value = nmod_poly([], q)
    for coefficient in factor:
        value = (value * (t - 1) + int(coefficient)) % phi
    return value


def mahler_upper(samples=2048):
    # |1+exp(i theta)| = 2 |cos(theta/2)|. The integrand is 1-Lipschitz
    # in theta, so the nearest grid point costs at most pi/samples.
    step = arb.pi() / samples
    total = sum((2 * abs((i * step).cos())).max(arb(1)).log() for i in range(samples))
    return total / samples + step


def check_determinant(factor, disc, mahler):
    d = factor.degree()
    if d == 1:
        assert disc == 1
        return
    roots = factor.complex_roots()
    assert sum(multiplicity for _, multiplicity in roots) == d
    height_sum = arb(int(factor.leading_coefficient())).log()
    for root, multiplicity in roots:
        height_sum += multiplicity * abs(root).max(abs(1 + root)).max(arb(1)).log()
    upper = 2 * (d - 1) * height_sum - d * (d - 1) * mahler
    upper += d * arb(d * (d + 1) // 2).log()
    assert arb(disc).log() < upper


def verify(n, a, b, c, primes, mahler, counts):
    factors = primitive_factors(n, a, b, c)
    disc = [
        abs(int(f.resultant(f.derivative())) // int(f.leading_coefficient()))
        for f in factors
    ]
    assert all(disc)
    for factor, discriminant in zip(factors, disc):
        check_determinant(factor, discriminant, mahler)
        counts["factor determinant checks"] += 1
    m = n - 1
    bad = 6 * n * m * a * b * c * (a + b or 1)
    for q in primes:
        if bad % q == 0:
            continue
        t = nmod_poly([0, 1], q)
        common = (a * t**m + b).gcd(c * (t - 1) ** m - b)
        divisors = Counter()
        for phi, multiplicity in common.factor()[1]:
            assert multiplicity == 1
            lift_modulus = reduce_poly(phi, q * q)
            u = nmod_poly([0, 1], q * q) % lift_modulus
            error = (a * pow(u, m, lift_modulus) + b) % lift_modulus
            assert all(int(z) % q == 0 for z in error)
            digit = nmod_poly([int(z) // q for z in error], q)
            derivative = a * m * pow(t, m - 1, phi)
            inverse = pow(derivative, q ** phi.degree() - 2, phi)
            correction = digit * inverse % phi
            u -= q * reduce_poly(correction, q * q)
            assert (a * pow(u, m, lift_modulus) + b) % lift_modulus == 0
            critical = (c * pow(u - 1, m, lift_modulus) - b) % lift_modulus
            direct = (
                a * pow(u, n, lift_modulus) + b + c * pow(u - 1, n, lift_modulus)
            ) % lift_modulus
            assert direct == (u - 1) * critical % lift_modulus
            if not critical:
                counts["deeper or exact"] += 1
                continue
            assert all(int(z) % q == 0 for z in critical)
            matching = [i for i, f in enumerate(factors) if not at_factor(f, t, phi, q)]
            assert len(matching) == 1
            i = matching[0]
            assert not at_factor(factors[i].derivative(), t, phi, q)
            divisors[i] += phi.degree()
            counts["valuation-one places"] += 1
            counts["geometric pairs"] += phi.degree()
            if len(factors) > 1:
                counts["places in a split section"] += 1
        for i, degree in divisors.items():
            assert disc[i] % q**degree == 0
    counts["sections"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    ctx.prec = 128
    mahler = mahler_upper()
    totals = Counter()
    primes = list(primerange(5, 252))
    traces = [2, -1]
    for n in range(2, 31):
        traces.append(-traces[n - 1] - 2 * traces[n - 2])
    for n in range(5, 31):
        sign = (-1) ** n
        trace = traces[n]
        quadratic_family = (1, sign, -sign * trace)
        assert trace and trace**2 <= 4 * 2**n
        assert X**2 + X + 2 in primitive_factors(n, *quadratic_family)
        for a, b, c in (
            (1, -1, -1),
            (1, -1, 1),
            (1, 1, 1),
            (3, 2, -7),
            (n + 1, -n, 2),
            (1, -1, 1 - 2**n),
            quadratic_family,
        ):
            verify(n, a, b, c, primes, mahler, totals)
    assert totals["sections"] == 182
    assert totals["geometric pairs"] > totals["valuation-one places"] > 0
    assert totals["places in a split section"] > 0
    print(dict(totals))
