"""Compare the predicted Newton polygons with the invariant recurrence over Z."""

from math import factorial

from check_factor_degrees import invariant_coefficients
from flint import fmpz, fmpz_poly


def valuation(n, q):
    assert n
    order = 0
    while n % q == 0:
        n //= q
        order += 1
    return order


def contact_index(q, exponent):
    if q == 2:
        return 2 ** (exponent + 1) // 3
    if q == 3:
        return (3**exponent - 1) // 2
    return q**exponent // 3


def admissible_constant(b, degree):
    D = factorial(3 * degree + 2) // (2 * factorial(2 * degree) * factorial(degree))
    for prime, a in fmpz(b).factor():
        q = int(prime)
        if q != 2 and contact_index(q, a) == degree and (D - b) % q ** (a + 1):
            return False
    return True


def lower_hull(points):
    hull = []
    for x, y in points:
        while len(hull) >= 2:
            a, b = hull[-2]
            c, d = hull[-1]
            if (d - b) * (x - c) < (y - d) * (c - a):
                break
            hull.pop()
        hull.append((x, y))
    return hull


def check():
    examples = {727, 751, 769, 1459, 8233}
    primes = {p for p in range(13, 501, 6) if fmpz(p).is_prime()} | examples
    x = fmpz_poly([0, 1])
    f, g, k = fmpz_poly([]), fmpz_poly([7]), 13 * (x + 2)
    c1, c2 = 2 * x + 3, 6 * x - x * x - 3
    checks = 0
    for r in range((max(primes) - 1) // 6 + 1):
        p = 6 * r + 1
        if p in primes:
            assert f == p * fmpz_poly(invariant_coefficients(p))
            for prime, h in fmpz(r).factor():
                q = int(prime)
                actual = lower_hull(
                    (i, valuation(c, q)) for i, c in enumerate(f.coeffs())
                )
                nodes = [(0, h)]
                for i in range(1, h + 1):
                    j = contact_index(q, i)
                    nodes.append((j, h - i))
                if nodes[-1][0] < r - 1:
                    nodes.append((r - 1, 0))
                assert actual == lower_hull(nodes), (p, q, actual, nodes)
                checks += 1
        f, g, k = g, k, f + c2 * g + c1 * k
    for d, limit, count in ((2, 420, 14), (3, 4620, 27), (4, 180180, 65)):
        assert (
            sum(
                admissible_constant(b, d) for b in range(1, limit + 1) if limit % b == 0
            )
            == count
        )
    print(f"Checked {checks} Newton polygons at {len(primes)} prime exponents.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
