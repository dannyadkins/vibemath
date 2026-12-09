"""Exact membership in every symmetric power of a plane Fermat curve."""

from itertools import count
from math import comb

from flint import fmpq_poly, fmpz, fmpz_mpoly_ctx, fmpz_poly

RING = fmpz_mpoly_ctx.get(("U", "V", "W"))
U, V, W = RING.gens()


def gradient_test(form, p):
    """Check all components by univariate polynomial arithmetic and Bezout."""
    if p < 3 or not fmpz(p).is_prime():
        raise ValueError("Expected an odd prime exponent.")
    terms = form.to_dict()
    degrees = {sum(m) for m in terms}
    if len(degrees) != 1 or degrees.pop() < 1:
        raise ValueError("Expected a homogeneous form of positive degree.")
    radical = RING.constant(1)
    for part, _ in form.factor_squarefree()[1]:
        radical *= part
    if radical % W == 0:
        return False  # The dual line W = 0 represents (0:0:1).
    e = radical.total_degree()
    c = next(i for i in range(e + 1) if radical(1, i, 0))
    entries = [
        f.to_dict() for f in (radical, *(radical.derivative(j) for j in range(3)))
    ]
    good = 0
    for a in count():
        # Restrict to (t, a+c*t, 1). A good fiber has e distinct affine points.
        shift = fmpq_poly([a, c])
        powers = [fmpq_poly([1])]
        for _ in range(e):
            powers.append(powers[-1] * shift)
        polys = [
            sum(
                (powers[j].left_shift(i) * k for (i, j, _), k in polynomial.items()),
                fmpq_poly([]),
            )
            for polynomial in entries
        ]
        f, *gradient = polys
        assert f.degree() == e
        if f.gcd(f.derivative()).degree() > 0:
            continue
        if sum((g**p % f for g in gradient), fmpq_poly([])) % f:
            return False
        good += 1
        if good > p * (e - 1):
            break
    if e < p:
        return True
    # Biduality leaves one possible nonlinear factor, the dual Fermat curve.
    # At the coordinate vertex its normalized Newton sum is minus its degree.
    # First remove the binary linear factors through that vertex.
    away = radical // radical.gcd(radical.derivative(0))
    assert away(1, 0, 0)
    return newton_value(away, p, (1, 0, 0)) == 0


def newton_value(form, p, node):
    """Evaluate the integral degree-p Chow equations at one dual-plane node."""
    value = form(*node)
    out = 0
    for j in range(3):
        elementary = [value] + [0] * p
        for exponent, coefficient in form.to_dict().items():
            other = int(coefficient)
            for axis in range(3):
                if axis != j:
                    other *= node[axis] ** exponent[axis]
            for i in range(1, min(p, exponent[j]) + 1):
                elementary[i] += (
                    other * comb(exponent[j], i) * node[j] ** (exponent[j] - i)
                )
        sums = [0]
        for k in range(1, p + 1):
            sums.append(
                sum(
                    (-1) ** (i - 1)
                    * elementary[i]
                    * value ** (i - 1)
                    * (k if i == k else sums[k - i])
                    for i in range(1, k + 1)
                )
            )
        out += sums[-1]
    return out


def line_witness(p):
    x = fmpz_poly([0, 1])
    b = 1 if p % 6 == 5 else 2
    residual, rem = divmod(
        x**p + (1 - x) ** p - 1, p * x * (x - 1) * (x * x - x + 1) ** b
    )
    assert not rem
    d = residual.degree()
    return sum(
        (
            a * (V - U) ** (d - j) * (V - W) ** j
            for j, a in enumerate(residual.coeffs())
        ),
        RING.constant(0),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cusp = U - V
    cube_pair = U**2 + V**2 + W**2 - U * V - V * W - W * U
    for p in (11, 13, 29):
        witness = line_witness(p)
        # Newton values can also be evaluated at a zero of the input form.
        for node in ((1, 1, 1), (0, 2, -1), (3, 4, 7)):
            assert newton_value(witness, p, node) == 0
        assert gradient_test(witness, p)
        if p <= 13:
            assert gradient_test(witness * cusp**2, p)
        assert gradient_test(cube_pair**2 * cusp, p)
        assert not gradient_test(cube_pair * (U + 2 * V - W) ** 2, p)
        assert not gradient_test((U * V + W**2) ** 2, p)
        assert not gradient_test(cusp * W, p)
    # The dual cubic passes the Gauss test. The Newton value detects it even
    # in a product containing a genuine Fermat line through the test vertex.
    dual = U**6 + V**6 + W**6 - 2 * (U**3 * V**3 + V**3 * W**3 + W**3 * U**3)
    assert (
        sum((dual.derivative(i) ** 3 for i in range(3)), RING.constant(0)) % dual == 0
    )
    assert newton_value(dual, 3, (1, 0, 0)) == -6
    assert not gradient_test(dual * (V - W), 3)
    assert gradient_test((U - V) ** 14 * (V - W) ** 3, 3)
    assert gradient_test(line_witness(11) * cube_pair * cusp * (V - W) * (U - W), 11)
    # Independent split-factor formula, including repeated factors and zeros.
    points = [(1, 2, -1), (1, 2, -1), (2, -3, 4)]
    form = (U + 2 * V - W) ** 2 * (2 * U - 3 * V + 4 * W)
    for node in ((2, 1, 4), (1, 2, 1), (1, 2, 5)):
        values = [sum(a * b for a, b in zip(pt, node)) for pt in points]
        expected = sum(
            sum(a**11 for a in pt) * (values[(i + 1) % 3] * values[(i + 2) % 3]) ** 11
            for i, pt in enumerate(points)
        )
        assert newton_value(form, 11, node) == expected
    print("Exact Gauss and Newton tests at 3, 11, 13, 29, including the dual cubic.")
