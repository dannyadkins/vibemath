"""Compute exact integral auxiliary forms and their orders at the cube-root pair."""

from math import comb, gcd, prod

from flint import arb, ctx, fmpz_mat, fmpz_poly, nmod_poly
from ratio_height import regular, split_primes


def chart(p, precision):
    """Solve v=A+sum_j t_j(v) u^j with u=scale*w, to finite precision."""
    m, a = (p - 2) // 3, (p + 1) // 6
    scale = 1 if precision < m else p
    weights = []
    for j in range(1, min(m, precision) + 1):
        c = m - j
        coeff = []
        for b in range((3 * j + 2) // 2 + 1):
            i = 3 * j + 2 - 2 * b
            n = i + b + c
            value, remainder = divmod(
                (-1) ** b * scale**j * comb(n, i) * comb(b + c, b), n
            )
            assert not remainder
            coeff.append(value)
        weights.append(fmpz_poly(coeff)(fmpz_poly([a, 1])))

    # Horner substitution and truncation in the nilpotent parameter.
    def evaluate(f, y, terms):
        out = fmpz_poly([])
        for coeff in reversed(f.coeffs()):
            out = (out * y).truncate(terms) + coeff
        return out

    series = fmpz_poly([])
    power = 1
    while power <= precision:
        terms = min(2 * power, precision + 1)
        # Newton step for y - sum (scale*w)^j t_j(A+y).
        rhs, deriv = fmpz_poly([]), fmpz_poly([1])
        for j, f in enumerate(weights[: terms - 1], 1):
            rhs += evaluate(f, series, terms - j).left_shift(j)
            deriv -= evaluate(f.derivative(), series, terms - j).left_shift(j)
        resid = (rhs - series).truncate(terms)
        inverse = fmpz_poly([1])
        for k in range(1, terms):
            inverse[k] = -(inverse * deriv)[k]
        series = (series + resid * inverse).truncate(terms)
        power *= 2
    rhs = sum(
        (
            evaluate(f, series, precision - j + 1).left_shift(j)
            for j, f in enumerate(weights, 1)
        ),
        fmpz_poly([]),
    )
    assert (series - rhs).truncate(precision + 1) == 0
    return scale, series


def check_fermat_series(p, scale, series, precision, q=1009):
    """Check the chart against the original cubic power sum in F_q[t]/t^N."""
    one = nmod_poly([1], q)
    zero = nmod_poly([], q)
    t = nmod_poly([0, 1], q)
    terms = 3 * precision + 3
    v = nmod_poly([(p + 1) // 6], q)
    for i, coeff in enumerate(series.coeffs()):
        v += (int(coeff) % q) * pow(scale, -i, q) * t ** (3 * i)
    pair = (t * t * v).truncate(terms)

    def multiply(a, b):
        c = [zero for _ in range(5)]
        for i in range(3):
            for j in range(3):
                c[i + j] += (a[i] * b[j]).truncate(terms)
        for i in (4, 3):
            # z^3 = t*z^2 - pair*z + 1.
            c[i - 1] += (t * c[i]).truncate(terms)
            c[i - 2] -= (pair * c[i]).truncate(terms)
            c[i - 3] += c[i]
        return c[:3]

    z = [zero, one, zero]
    out = [one, zero, zero]
    for bit in bin(p)[2:]:
        out = multiply(out, out)
        if bit == "1":
            out = multiply(out, z)
    trace = 3 * out[0] + t * out[1] + (t * t - 2 * pair) * out[2]
    assert not trace.truncate(terms)


def contact(p, e):
    assert p % 6 == 5 and 0 < e < p and e % 3 == 0
    mons = [
        (e - 3 * c - 2 * b, b, c)
        for c in range(e // 3 + 1)
        for b in range((e - 3 * c) // 2 + 1)
    ]
    n = len(mons)
    precision = n + 3
    scale, y = chart(p, precision)
    check_fermat_series(p, scale, y, precision)
    powers = [fmpz_poly([1])]
    for _ in range(e // 2):
        powers.append((powers[-1] * y).truncate(precision + 1))
    cols = [
        (powers[b] * scale ** (e // 3 - c)).left_shift(e // 3 - c) for _, b, c in mons
    ]
    matrix = fmpz_mat([[col[k] for col in cols] for k in range(n - 1)])
    kernel, dim = matrix.nullspace()
    assert dim > 0
    vector = [int(kernel[i, 0]) for i in range(n)]
    content = gcd(*vector)
    vector = [z // content for z in vector]
    jet = sum((v * f for v, f in zip(vector, cols)), fmpz_poly([]))
    order = next(k for k in range(n - 1, precision + 1) if jet[k])
    assert all(jet[k] == 0 for k in range(order))
    norm = sum(
        abs(v) * 3**a * (9 * ((p + 1) // 6) - 3) ** b
        for (a, b, _), v in zip(mons, vector)
    )
    return order, int(jet[order]), norm


def decimal_floor(logarithm):
    exact = (logarithm / arb(10).log()).floor().unique_fmpz()
    assert exact is not None
    return int(exact)


def bounds(p, d, forms):
    """Decimal exponents valid in the cusp and cube-root disks, respectively."""
    primes = split_primes(p, d)
    assert primes
    log_m = arb(prod(primes)).log()
    # 2 >= 2^(d/p) and d+1 >= sqrt(d+1).
    cusp = decimal_floor(
        (p - d) * arb(p).log() + p * log_m - (d + 1) * arb(2).log() - arb(d + 1).log()
    )
    if d % 2:
        return cusp, None
    # Order five for the conic, including at p. A good auxiliary prime
    # excludes a global point on the conic by the leading coefficient test.
    a = (p + 1) // 6
    best = decimal_floor(
        5 * (arb(p).log() + log_m)
        - d * arb(9 * a - 3).log() / 2
        - arb(2 * (d + 1)).log()
    )
    for e, (k, lead, norm) in forms.items():
        if all(lead % q == 0 for q in primes):
            continue
        m = (p - 2) // 3
        # Pass at p to rho^m=p. Substitution u=rho*w makes all
        # chart coefficients integral and costs at most d*k/m in valuation.
        p_power = (6 * k * m - d * k + m - 1) // m
        best = max(
            best,
            decimal_floor(
                (6 * k * log_m + p_power * arb(p).log() - d * arb(norm).log()) / e
                - arb(2 * (d + 1)).log()
            ),
        )
    return cusp, best


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    ctx.prec = 160
    published = {29: (45, 156, 11, 83, 10, 80, 8, 76), 65537: (255885,)}
    for p, exponents in published.items():
        assert regular(p)
        forms = {}
        for e in range(3, (18 if p == 29 else 30) + 1, 3):
            k, lead, norm = contact(p, e)
            forms[e] = (k, lead, norm)
            print("contact", p, e, 3 * k, "norm bits", norm.bit_length(), flush=True)
        for d, expected in enumerate(exponents, start=2):
            cusp, central = bounds(p, d, forms)
            lower = cusp if central is None else min(cusp, central)
            assert lower >= expected
            print("height exponent", p, d, lower, flush=True)
