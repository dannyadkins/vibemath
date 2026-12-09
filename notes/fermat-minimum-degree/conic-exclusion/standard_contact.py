"""Plane forms on the standard Fermat residue divisors at 29 and 59."""

from flint import fmpz_poly, nmod_mat, nmod_poly

EXPONENT = 29
PATTERNS = ((1, 8), (3, 5), (5, 2))


def newton_sum(total, product, length):
    """Power sum of degree 29 in the two roots, truncated in the parameter."""
    older, newer = 2 + 0 * total, total
    for _ in range(2, EXPONENT + 1):
        older, newer = newer, (total * newer - product * older).truncate(length)
    return newer


def quadratic_center(q, length):
    """Compute v=xy-x-y as a series in u=x+y-1 on the sixth-root branch."""
    u = fmpz_poly([0, 1])
    total = 1 + u
    divisor = EXPONENT if q == EXPONENT else 1

    def equation(v):
        # At 29 the omitted pure term u^29 vanishes to this precision.
        residual = newton_sum(total, total + v, length) - 1
        assert all(int(c) % divisor == 0 for c in residual.coeffs())
        return residual // divisor

    derivative = int((equation(u) - equation(0))[1]) % q
    v = 0 * u
    for order in range(1, length):
        correction = -int(equation(v)[order]) * pow(derivative, -1, q) % q
        v += correction * u**order
    assert all(int(c) % q == 0 for c in equation(v).coeffs())
    return nmod_poly([int(c) for c in v.coeffs()], q)


def torus_powers(q, precision, degree):
    """Powers of x and y in the rank-two algebra with basis 1,x."""
    u = nmod_poly([0, 1], q)
    total = 1 + u
    product = total + quadratic_center(q, precision)

    def multiply(left, right):
        a, b = left
        c, d = right
        return (
            (a * c - product * b * d).truncate(precision),
            (a * d + b * c + total * b * d).truncate(precision),
        )

    one, zero = total - u, 0 * u

    def powers(element):
        result = [(one, zero)]
        for _ in range(degree):
            result.append(multiply(result[-1], element))
        return result

    return multiply, powers((zero, one)), powers((total, -one))


def evaluation_rank(q, cusp_order, pair_order, degree):
    return ordered_rank(q, (cusp_order,) * 3, pair_order, degree)


def ordered_rank(q, cusp_orders, pair_order, degree):
    if pair_order:
        multiply, x_powers, y_powers = torus_powers(q, max(2, pair_order), degree)
    rows = []
    for i in range(degree + 1):
        for j in range(degree + 1 - i):
            exponents = (i, j, degree - i - j)
            # At cusp h, cyclically put the coordinates equal to (t,1,-1).
            entries = [
                (-1) ** exponents[(h + 2) % 3] if exponents[h] == n else 0
                for h in range(3)
                for n in range(cusp_orders[h])
            ]
            if pair_order:
                pair = multiply(x_powers[i], y_powers[j])
                entries.extend(
                    (-1) ** exponents[2] * int(poly[n])
                    for poly in pair
                    for n in range(pair_order)
                )
            rows.append(entries)
    return nmod_mat(rows, q).rank()


if __name__ == "__main__":
    for q in (29, 59):
        v = quadratic_center(q, 8)
        expected = [0, 0, 5, 0, 0, 7, 22, 1] if q == 29 else [0, 0, 5, 0, 0, 14, 45, 3]
        assert [int(v[n]) for n in range(8)] == expected
        for a, b in PATTERNS:
            ranks = [evaluation_rank(q, a, b, e) for e in range(1, 7)]
            assert ranks == [3, 6, 10, 15, 18, 19]
            print(f"q={q} cusp={a} pair={b} ranks={ranks}")
