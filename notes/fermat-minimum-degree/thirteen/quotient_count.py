"""Bound the number of rational permutation orbits using the good prime five."""

from itertools import product
from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_mat, nmod_poly

Q = 5
context = fmpz_mpoly_ctx.get(("s", "b", "c"))
s, b, c = context.gens()
powers = [3, s, s * s - 2 * b]
for k in range(3, 14):
    powers.append(s * powers[-1] - b * powers[-2] + c * powers[-3])
F = powers[13]
DIFFERENTIALS = [(7 - 2*i - 3*j, i, j) for i in range(4) for j in range(3)
                 if 2*i + 3*j <= 7]


def jet_rows(point, length):
    """Canonical evaluations in a uniformizer on the smooth quotient."""
    fixed = next(i for i, value in enumerate(point) if value)
    dependent = next(i for i in range(3) if i != fixed and F.derivative(i)(*point) % Q)
    free = 3 - fixed - dependent
    ramification = {(0, 1, 0): 2, (0, 0, 1): 3}.get(point, 1)
    precision = ramification * length
    t = nmod_poly([0, 1], Q)
    coords = [nmod_poly([v], Q) for v in point]
    coords[free] += t

    def evaluate(terms):
        result = nmod_poly([], Q)
        for monomial, coefficient in terms:
            term = nmod_poly([int(coefficient)], Q)
            for x, exponent in zip(coords, monomial):
                term = (term * x**int(exponent)).truncate(precision)
            result += term
        return result

    inverse = pow(int(F.derivative(dependent)(*point)), -1, Q)
    for k in range(1, precision):
        error = int(evaluate(F.terms())[k])
        coords[dependent] -= (inverse * error) * t**k
    assert not evaluate(F.terms())
    forms = [evaluate([(monomial, 1)]) for monomial in DIFFERENTIALS]
    return [[int(form[k]) for form in forms]
            for k in range(ramification - 1, precision, ramification)]


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    points = [(1, i, j) for i, j in product(range(Q), repeat=2) if F(1, i, j) % Q == 0]
    points += [(0, 1, 0), (0, 0, 1), (0, 2, 2)]
    assert len(points) == 6 and all(F(*pt) % Q == 0 for pt in points)
    assert len(DIFFERENTIALS) == 8
    # Shu, Corollary 4.18, for (r, delta, p) = (2, 1, 13).
    ratio = 4 * pow(27, -1, 13**2)
    quotient = (pow(ratio, 12, 13**2) - 1) // 13
    selmer_parameter = quotient * 4 * pow(27, -1, 13) % 13
    assert selmer_parameter == 6 and pow(selmer_parameter, 6, 13) == 12
    jets = [jet_rows(point, 3) for point in points]
    tested = 0
    for orders in product(range(4), repeat=6):
        if sum(orders) != 3:
            continue
        tested += 1
        rows = [row for block, order in zip(jets, orders) for row in block[:order]]
        assert nmod_mat(rows, Q).rank() == 3, orders
    assert tested == 56
    print("All 56 degree-three jet conditions have rank three; at most eight rational points.")


def check_small_coefficients():
    """Exclude integral cubics in a trace and second-coefficient box, for every c."""
    by_c = [[] for _ in range(5)]
    for (i, j, k), coefficient in F.terms():
        by_c[k].append((i, j, int(coefficient)))
    tested = 0
    for trace in range(13, 261, 13):
        blocks = [[(j, a * trace**i) for i, j, a in terms] for terms in by_c]
        for second in range(-5000, 5001):
            polynomial = fmpz_poly([sum(a * second**j for j, a in terms)
                                    for terms in blocks])
            assert polynomial.degree() == 4 and not polynomial.roots(), (trace, second)
            tested += 1
    assert tested == 200020
    print(f"Excluded every integral constant coefficient for {tested} pairs.")


if __name__ == "__main__":
    verify()
    check_small_coefficients()
