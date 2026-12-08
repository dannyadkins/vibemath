"""Check the two local lifting comparisons over prime residue fields."""

from collections import Counter

from sympy import primerange


def solve_two(q, a, b, c, d, u, v):
    inv = pow((a * d - b * c) % q, -1, q)
    return (inv * (d * u - b * v) % q, inv * (a * v - c * u) % q)


def check(conic, p, q, order, counts):
    a, b, c, d, e, k = conic
    n = p - 1
    q2 = q * q

    def f(x, y):
        return a * x * x + b * x * y + c * y * y + d * x + e * y + k

    def grad(x, y):
        return 2 * a * x + b * y + d, b * x + 2 * c * y + e

    def g(x, y, modulus):
        A, B = grad(x, y)
        return (pow(x, n, modulus) * B - pow(y, n, modulus) * A) % modulus

    for x in range(1, q):
        for y in range(1, q):
            if f(x, y) % q or g(x, y, q):
                continue
            A, B = grad(x, y)
            gx = n * pow(x, n - 1, q) * B + b * pow(x, n, q) - 2 * a * pow(y, n, q)
            gy = 2 * c * pow(x, n, q) - n * pow(y, n - 1, q) * A - b * pow(y, n, q)
            S = n * (y * B + x * A) * A * B - x * y * (
                2 * a * B * B - 2 * b * A * B + 2 * c * A * A
            )
            if A * B * (x * A + y * B) * S % q == 0:
                continue
            # Tangential derivative of g at a critical reduction.
            assert ((B * gx - A * gy) * x * y * A * B - pow(x, n, q) * B * S) % q == 0
            dx, dy = solve_two(q, A, B, gx, gy, -f(x, y) // q, -g(x, y, q2) // q)
            xc, yc = x + q * dx, y + q * dy
            assert f(xc, yc) % q2 == g(xc, yc, q2) == 0
            if pow(y, order, q) == 1:
                residual = ((pow(y, order, q2) - 1) % q2) // q
                dx, dy = solve_two(
                    q, A, B, 0, order * pow(y, order - 1, q), -f(x, y) // q, -residual
                )
                xs, ys = x + q * dx, y + q * dy
                assert f(xs, ys) % q2 == 0 and pow(ys, order, q2) == 1
                assert (g(xs, ys, q2) == 0) == (pow(yc, order, q2) == 1)
                counts["slice_disk"] += 1
                if g(xs, ys, q2):
                    counts["separate_mod_q_squared"] += 1
            constant = (pow(xc, p, q2) + pow(yc, p, q2) - 1) % q2
            if not constant or constant % q:
                continue
            # On the smooth conic x is a parameter. Check the second-order
            # coefficient directly using the implicit series for y(x).
            linear = -A * pow(B, -1, q) % q
            quadratic = -(a + b * linear + c * linear * linear) * pow(B, -1, q) % q
            first = p * (pow(x, n, q) + pow(y, n, q) * linear)
            second = (p * n // 2) * (pow(x, n - 1, q) + pow(y, n - 1, q) * linear**2)
            second += p * pow(y, n, q) * quadratic
            assert first % q == 0 and second % q != 0
            counts["eisenstein_disk"] += 1


def main():
    # Includes (x+y+1)^2-2(x-y+3)^2, a pair of conjugate lines.
    conics = [
        (1, 0, 0, 0, -1, 1),
        (1, 0, 1, 0, 0, -3),
        (1, 2, -1, 3, -2, 5),
        (-1, 6, -1, -10, 14, -17),
    ]
    counts = Counter()
    for C in conics:
        for p in (11, 13, 17, 19, 23):
            for q in primerange(7, 151):
                if q != p:
                    check(C, p, q, 5, counts)
    assert counts["slice_disk"] >= counts["separate_mod_q_squared"] > 0
    assert counts["eisenstein_disk"] > 0
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
