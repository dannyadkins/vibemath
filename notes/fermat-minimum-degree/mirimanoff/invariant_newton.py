"""Compare the predicted Newton polygons with the invariant recurrence over Z."""

from check_factor_degrees import invariant_coefficients
from flint import fmpz, fmpz_poly


def valuation(n, q):
    assert n
    order = 0
    while n % q == 0:
        n //= q
        order += 1
    return order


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
                    if q == 2:
                        j = 2 ** (i + 1) // 3
                    elif q == 3:
                        j = (3**i - 1) // 2
                    else:
                        j = q**i // 3
                    nodes.append((j, h - i))
                if nodes[-1][0] < r - 1:
                    nodes.append((r - 1, 0))
                assert actual == lower_hull(nodes), (p, q, actual, nodes)
                checks += 1
        f, g, k = g, k, f + c2 * g + c1 * k
    print(f"Checked {checks} Newton polygons at {len(primes)} prime exponents.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
