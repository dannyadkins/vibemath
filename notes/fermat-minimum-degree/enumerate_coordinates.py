"""Match Fermat coordinate polynomials exactly in a finite coefficient box."""

import argparse
from itertools import product
from math import gcd

from flint import fmpq_mat, fmpq_poly, fmpz, fmpz_poly

X = fmpz_poly([0, 1])
T = fmpq_poly([0, 1])


def key(poly):
    return tuple(int(c) for c in poly.coeffs())


def positive_primitive(poly):
    primitive = poly // poly.content()
    return primitive if primitive.leading_coefficient() > 0 else -primitive


def residue_power(x, exponent, modulus):
    value = fmpq_poly([1])
    while exponent:
        if exponent % 2:
            value = value*x % modulus
        exponent //= 2
        if exponent:
            x = x*x % modulus
    return value


def from_power_basis(f, p):
    """Return the power's primitive minimal polynomial and its inverse coordinate."""
    d = f.degree()
    modulus = fmpq_poly(f)
    power = residue_power(T, p, modulus)
    basis = [fmpq_poly([1])]
    for _ in range(d):
        basis.append(basis[-1]*power % modulus)

    def matrix(columns):
        return fmpq_mat(d, len(columns), [col[i] for i in range(d) for col in columns])

    coeffs = matrix(basis[:-1])
    x = T % modulus
    rhs = matrix([basis[d], x])
    solved = coeffs.solve(rhs)
    minimal = fmpq_poly([-solved[i, 0] for i in range(d)] + [1])
    inverse = fmpq_poly([solved[i, 1] for i in range(d)])
    powered = positive_primitive(minimal.numer())
    assert powered.leading_coefficient() == f.leading_coefficient()**p
    assert powered[0] == f[0]**p
    assert inverse(power) % modulus == x
    return powered, inverse


def matches(candidates, p):
    table = {}
    for f in candidates:
        minimum, inverse = from_power_basis(f, p)
        k = key(minimum)
        assert k not in table
        table[k] = f, inverse
    for k, (f, _) in table.items():
        minimum = fmpz_poly(list(k))
        partner = key((-1)**f.degree() * minimum(1-X))
        if partner not in table:
            continue
        g, inverse = table[partner]
        model = fmpq_poly(f)
        xp = residue_power(T, p, model)
        y = inverse(1-xp) % model
        assert fmpq_poly(g)(y) % model == 0
        assert (xp + residue_power(y, p, model) - 1) % model == 0
        yield f, g, y


def box(p, d, height):
    norm_polynomial = 1-X**p
    norms = {a**p for a in range(-height, height+1)}
    tested = kept = 0
    candidates = []
    for leading in range(1, height+1):
        for lower in product(range(-height, height+1), repeat=d):
            if not lower[0] or gcd(leading, *lower) != 1:
                continue
            f = fmpz_poly([*lower, leading])
            tested += 1
            if (-1)**d * f.resultant(norm_polynomial) not in norms:
                continue
            factors = f.factor()[1]
            if factors != [(f, 1)] or f(1) == 0:
                continue
            candidates.append(f)
            kept += 1
    results = list(matches(candidates, p))
    print(f"degree {d}: {tested} primitive inputs, {kept} norm-compatible irreducibles, "
          f"{len(results)} ordered closed points")
    return results


def references():
    for p in [11, 13, 17, 19, 23, 29]:
        section = X**p + (1-X)**p - 1
        fs = [f for f, mult in section.factor()[1] if f.degree() > 2]
        found = list(matches(fs, p))
        assert len(found) == len(fs) == 1
        f, g, y = found[0]
        assert f == g and f.degree() == p-(5 if p % 6 == 5 else 7) and y == 1-T
    # Test the denominator and inverse calculation on a nonmonic input.
    f = fmpz_poly([2, 1, 2])
    assert f.factor()[1] == [(f, 1)]
    from_power_basis(f, 29)
    print("Recovered the distinguished-line orbits at 11, 13, 17, 19, 23 and 29.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime", type=int, default=29)
    parser.add_argument("--max-degree", type=int, default=6)
    parser.add_argument("--height", type=int, default=2)
    args = parser.parse_args()
    if (args.prime < 11 or not fmpz(args.prime).is_prime() or args.height < 1 or
            not 1 <= args.max_degree <= args.prime-2):
        parser.error("Require a prime at least 11, positive height and degrees from 1 through p-2.")
    references()
    for d in range(1, args.max_degree+1):
        for f, g, y in box(args.prime, d, args.height):
            print("  x has polynomial", f, "and y =", y, "with polynomial", g)
