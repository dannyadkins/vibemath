"""Norm-one unit sieve for degree-two integral modular fibers on F_29/S_3."""

from collections import Counter
from math import prod

from flint import fmpz, fq_default_ctx, fq_default_poly_ctx
from cuspidal_descent import CUBE, P, cusp_polynomial, prime_field_points, quotient_equation


def test_prime(q, equation):
    exponent = (q - 1) // P
    omega = next(t for a in range(2, q) if (t := pow(a, exponent, q)) != 1)
    assert pow(omega, P, q) == 1
    etas = [(pow(omega, i, q) + pow(omega, -i, q)) % q for i in range(1, 15)]
    normalizers = [pow(cusp_polynomial(e, CUBE), -1, q) for e in etas]

    # Two rational reductions. Each allowed point has c and U nonzero.
    signatures = Counter()
    for pt in prime_field_points(q, equation):
        s, b, c = pt
        if c == 0:
            continue
        unit = (s * b * pow(c, -1, q) - 1) % q
        assert unit != 0
        values = [cusp_polynomial(e, pt) * m % q for e, m in zip(etas, normalizers)]
        assert all(values)
        inverse = pow(values[0], -1, q)
        signatures[unit, tuple(pow(v * inverse % q, exponent, q) for v in values[1:])] += 1
    count = sum(
        multiplicity * signatures.get((pow(u, -1, q), tuple(pow(a, -1, q) for a in row)), 0)
        for (u, row), multiplicity in signatures.items()
    )

    # A conjugate pair. Enumerate U of norm one, then solve a degree-at-most-14
    # polynomial, avoiding an enumeration of all q^2 possible b coordinates.
    field = fq_default_ctx(q, 2)
    ring = fq_default_poly_ctx(field)
    gen = field.gen()
    conjugate_gen = gen**q
    norm_one = [field(1)] + [(gen + a) / (conjugate_gen + a) for a in range(q)]
    assert len(set(norm_one)) == q + 1 and all(u**(q + 1) == 1 for u in norm_one)
    weights = [(field(e), field(m)) for e, m in zip(etas, normalizers)]
    full_exponent = (q * q - 1) // P
    quadratic_survivors = 0

    def test_quadratic(pt):
        first = cusp_polynomial(weights[0][0], pt) * weights[0][1]
        assert first != 0
        for eta, scale in weights[1:]:
            value = cusp_polynomial(eta, pt) * scale
            assert value != 0
            if (value / first)**full_exponent != 1:
                return 0
        return 1

    # All noncentral s=0 points have a unique representative (0,t,t).
    mixed = ring([sum(v for i, j, h, v in equation if i == 0 and j + h == a) for a in range(15)])
    for t, _ in mixed.roots():
        if t != 0 and t**q != t:
            quadratic_survivors += test_quadratic((field(0), t, t))

    # With s=1 and b=(1+U)c, the coefficient of c^a is a polynomial in 1+U.
    columns = [
        ring([sum(v for _, j, h, v in equation if j == i and h + j == a) for i in range(a + 1)])
        for a in range(15)
    ]
    for u in norm_one:
        polynomial = ring([f(1 + u) for f in columns])
        assert polynomial[0] == 1
        for c, _ in polynomial.roots():
            b = (1 + u) * c
            if b**q != b or c**q != c:
                quadratic_survivors += test_quadratic((field(1), b, c))
    assert quadratic_survivors % 2 == 0
    return count, quadratic_survivors // 2


if __name__ == "__main__":
    equation = quotient_equation()
    primes = [q for q in range(1 + 2*P, 20001, 2*P) if fmpz(q).is_prime()]
    assert len(primes) == 84
    for q in primes:
        assert fmpz(q).is_prime() and (q - 1) % P == 0
        counts = test_prime(q, equation)
        print(q, counts, flush=True)
        assert counts == (1, 0)  # The unique rational pair is W + W.
    modulus = 7 * prod(primes)
    # M < 10^7830 in the independent degree-thirteen contact certificate.
    norm_factor = 10**15660 * 232**26
    assert modulus**104 > norm_factor * 10**(13 * 1376)
    assert modulus**208 > norm_factor * 10**(13 * 3961)
    print("All 84 split primes isolate the doubled cube-root point.")
    print("Trace bounds exceed 10^1376, or 10^3961 when all primes are unramified.")
