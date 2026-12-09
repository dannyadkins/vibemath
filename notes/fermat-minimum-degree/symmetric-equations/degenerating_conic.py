"""Certify a degree-54 Fermat intersection in a family approaching a double line."""

from math import lcm

from flint import fmpz, fmpz_mod_poly_ctx, nmod_poly


def coordinate_mod(p, b, q):
    """Power sum of three roots with sum b, pair sum -b and one root x."""
    x = nmod_poly([0, 1], q)
    r = x**3 - b * x**2 - b * x
    older, old, value = (nmod_poly([z], q) for z in (3, b, b * b + 2 * b))
    for _ in range(3, p + 1):
        older, old, value = old, value, b * value + b * old + r * older
    return value


def certificate(p):
    """Use reductions of the member b=p, recording the exponent period."""
    degree = p - 2
    possible = set(range(1, degree // 2 + 1))
    period = 1
    witness = None
    for q in range(3, 1000, 2):
        if q == p or not fmpz(q).is_prime():
            continue
        f = coordinate_mod(p, p % q, q)
        if f.degree() != degree:
            continue
        unit, factors = f.factor()
        product = nmod_poly([unit], q)
        sizes = {0}
        ring = fmpz_mod_poly_ctx(q)
        for factor, multiplicity in factors:
            assert ring([int(c) for c in factor.coeffs()]).is_irreducible()
            product *= factor**multiplicity
            for _ in range(multiplicity):
                sizes |= {s + factor.degree() for s in sizes}
        assert product == f
        smaller = possible & sizes
        used = smaller != possible
        if used:
            print("factor degrees", q, [(g.degree(), e) for g, e in factors])
            possible = smaller
        if witness is None:
            for x in range(q):
                disc = p * p + 4 * p + 2 * p * x - 3 * x * x
                if (
                    f(x) == 0
                    and f.derivative()(x)
                    and pow(disc, (q - 1) // 2, q) == q - 1
                ):
                    witness = q, x
                    used = True
                    break
        if used:
            order = next(j for j in range(1, q) if pow(p, j, q) == 1)
            period = lcm(period, order)
        if not possible and witness is not None:
            return period, witness
    raise AssertionError("Incomplete certificate")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    period, witness = certificate(29)
    assert (period, witness) == (90, (19, 17))
    print("period and nonsquare witness", period, witness)
