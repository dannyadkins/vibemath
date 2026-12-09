"""Check the regularized Wendt valuation and its Fermat discriminant divisibility."""

from functools import cache

from flint import arb, ctx, fmpz, fmpz_poly, nmod_poly

X = fmpz_poly([0, 1])


@cache
def wendt(n):
    """Absolute product of the nonzero values of 1+zeta-eta on mu_n squared."""
    roots = X**n - 1
    translated = (1 + X) ** n - 1
    if n % 6:
        return abs(roots.resultant(translated))
    # At each of the two deleted zeta the remaining product is n times a unit.
    return n**2 * abs((roots // (X**2 + X + 1)).resultant(translated))


def valuation(a, q):
    assert a
    v = 0
    while a % q == 0:
        a //= q
        v += 1
    return v


def growth(n, q):
    """Predicted increase from the preceding q-power level."""
    a = valuation(n, q)
    assert a >= 1 and (q >= 5 or a >= 2)
    m = n // q**a
    x = nmod_poly([0, 1], q)
    common = (x**m - 1).gcd((1 + x) ** m - 1)
    rational = common.gcd(pow(x, q, common) - x).degree() if common.degree() else 0
    return q ** (a - 1) * ((q + 1) * common.degree() + rational)


def verify():
    count = 0
    for n in range(1, 321):
        for q, a in fmpz(n).factor():
            q, a = int(q), int(a)
            if q < 5 and a < 2:
                continue
            assert valuation(wendt(n), q) - valuation(wendt(n // q), q) == growth(n, q)
            count += 1
    primes = 0
    for p in range(11, 180):
        if not fmpz(p).is_prime():
            continue
        b = 1 if p % 6 == 5 else 2
        residual = ((X**p + (1 - X) ** p - 1) // p) // (
            X * (X - 1) * (X**2 - X + 1) ** b
        )
        disc = abs(residual.resultant(residual.derivative()))
        assert disc and wendt(p - 1) % disc == 0
        if p <= 43:
            plus = residual(-X)
            for a in range(-4, 5):
                for b0 in range(-4, 5):
                    if a or b0:
                        relation = X ** max(a, 0) * (1 + X) ** max(b0, 0) - X ** max(
                            -a, 0
                        ) * (1 + X) ** max(-b0, 0)
                        assert plus.gcd(relation).degree() == 0
        if p <= 83:
            with ctx.workprec(128):
                m = sum(
                    e * abs(z).max(arb(1)).log() for z, e in residual.complex_roots()
                )
                constant = 1 if b == 1 else (p - 1) // 6
                error = arb(disc).log() - (p - 2) * m + 2 * b * arb(constant).log()
                assert abs(error) < 1
        primes += 1
    return count, primes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(verify())
