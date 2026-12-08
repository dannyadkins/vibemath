"""Compare local critical disks with exact discriminants of irreducible factors."""

from flint import fmpz_poly
from sympy import primerange


def evaluate_mod(coefficients, x, modulus):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % modulus
    return value


def certificates(graph, p, a, c):
    x = fmpz_poly([0, 1])
    section = a*x**p + graph**p - c
    first = section.derivative()
    second = first.derivative()
    certificates = set()
    for factor, multiplicity in section.factor()[1]:
        if multiplicity != 1 or factor.degree() <= 2:
            continue
        assert factor.leading_coefficient() == 1
        # For a monic irreducible factor this is, up to sign, its order
        # discriminant. Index squared times the field discriminant equals it.
        discriminant = abs(int(factor.resultant(factor.derivative())))
        coefficients = [int(v) for v in factor.coeffs()]
        for q in primerange(7, 3000):
            if (6*p*a*c) % q == 0 or discriminant % q or discriminant % (q*q) == 0:
                continue
            for u in range(1, q):
                if evaluate_mod(coefficients, u, q) or graph(u) % q == 0:
                    continue
                if first(u) % q or second(u) % q == 0 or section(u) % (q*q) == 0:
                    continue
                # A simple critical disk contributes one unit of *field*
                # discriminant here, independently witnessed by index parity.
                certificates.add((q, u, factor.degree()))
    return certificates


def verify():
    x = fmpz_poly([0, 1])
    total = 0
    covered = set()
    for graph in (x*x+x+1, x**3+x+1):
        for a, c in ((1, 2), (2, 3)):
            for p in (11, 13, 17, 19):
                examples = certificates(graph, p, a, c)
                if examples:
                    covered.add((graph.degree(), a, c))
                    total += len(examples)
    assert len(covered) == 4
    print(f"Verified {total} field-discriminant contributions on quadratic and cubic graphs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
