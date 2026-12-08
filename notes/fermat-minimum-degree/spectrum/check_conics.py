"""Check the two predicted gap endpoints by exact elimination over Q."""

from sympy import Poly, primerange, resultant, symbols


def verify():
    x, y = symbols("x y")
    line = x + y + 1
    cusp_conic = (x + 1) * (y + 1) - 2 * line**2
    norm_form = x**2 + y**2 + 1 - x * y - x - y
    count = 0
    for p in primerange(11, 101):
        if p % 6 == 1:
            conic = cusp_conic
            trivial_factor = (x * (x + 1)) ** 2
            loss = 4
        else:
            conic = norm_form + ((p - 1) // 2) * line**2
            trivial_factor = (x**2 + x + 1) ** 5
            loss = 10
        projection = Poly(resultant(x**p + y**p + 1, conic, y), x)
        residual = projection.exquo(Poly(trivial_factor, x)).primitive()[1]
        assert residual.degree() == 2 * p - loss, p
        assert residual.gcd(Poly(trivial_factor, x)).degree() == 0, p
        assert residual.is_irreducible, p
        count += 1
    print(f"Verified {count} irreducible residual projections for 11 <= p < 101.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
