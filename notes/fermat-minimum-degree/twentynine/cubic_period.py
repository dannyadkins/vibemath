"""Periodic first Kummer test at the two inert cubic Fermat residues."""

from functools import cache
from itertools import product
from math import gcd
from flint import fmpz_mat, fmpz_poly, nmod_poly


PERIOD = {3: 210, 4: 120, 5: 930}
MODULUS = {3: 11, 4: 19, 5: 37}


def mod4(bits, size):
    return nmod_poly([(bits >> j) & 1 for j in range(size)], 4)


@cache
def projection_norms(power, x0, digit, degree=3):
    """Norm polynomials of all three hyperelliptic coordinates, modulo four."""
    modulus = mod4(MODULUS[degree], degree + 1)
    exponent = 2 * ((1 << degree) - 1)
    x = mod4(x0, degree) + 2 * mod4(digit, degree)
    y = pow(-1 - pow(x, power, modulus), pow(power, -1, exponent), modulus)
    assert (pow(x, power, modulus) + pow(y, power, modulus) + 1) % modulus == 0
    xyz = (x, y, nmod_poly([1], 4))
    root = nmod_poly([0, 1], 4)
    norms = []
    for k in range(3):
        t = (
            -(xyz[(k + 1) % 3] * xyz[(k + 2) % 3] * pow(xyz[k], exponent - 2, modulus))
            % modulus
        )
        columns = []
        for _ in range(degree):
            columns.append([int(t[i]) for i in range(degree)])
            t = t * root % modulus
        char = fmpz_mat(columns).transpose().charpoly()
        norms.append(
            tuple(((-1) ** j * int(char[degree - j])) % 4 for j in range(degree + 1))
        )
    return tuple(norms)


@cache
def series_data(norm, k):
    x = fmpz_poly([0, 1])
    Q = fmpz_poly(list(norm))
    G, rem = divmod(Q(x * x) - Q * Q, fmpz_poly([2]))
    assert not rem and G[0] == 0
    t = nmod_poly([0, 1], 2)
    q = nmod_poly(list(norm), 2)
    period = PERIOD[len(norm) - 1]
    assert q.degree() == len(norm) - 1 and q(1) == 1
    numerator = nmod_poly([int(c) for c in G.coeffs()], 2)
    # Multiply each series by the common denominator 1+T^period. Coefficients repeat
    # for positive indices (including zero for the strictly proper shifts).
    den = q * q * (1 + t**k) ** 2
    mult, rem = divmod(1 + t**period, den)
    assert not rem
    base = numerator * t**k * (1 + t**k) * mult
    shift0 = numerator * t**k * mult
    shift1 = numerator * (1 + t**k) * mult
    assert base.degree() <= period and max(shift0.degree(), shift1.degree()) < period
    return base, shift0, shift1


@cache
def symbols(norm, p):
    period = PERIOD[len(norm) - 1]
    bits = []
    for k in (1, 3, 5):
        base, square, linear = series_data(norm, k)
        r = p % period
        ordinary = int(base[r]) ^ (int(base[period]) if r == 0 else 0)
        if k in (1, 3):
            bits.append(ordinary)
        h = (p + k) // 2
        r = (p - h) % period
        bits.append(ordinary ^ int(square[r]) ^ ((h % 2) * int(linear[r])))
    return tuple(bits)


def survivors(p):
    answer = []
    for x0, digit in product((2, 3), range(8)):
        norms = projection_norms(p % 14, x0, digit)
        if not any(any(symbols(norm, p)) for norm in norms):
            answer.append((x0, digit))
    return answer


def deep_cyclic_test():
    """The A_3 digit on cycle differences for p=29 modulo 42."""
    from selmer_sieve import field, basis

    F = field(3)
    p, g = 29, 14
    for x, y in ((2, 3), (3, 2)):
        assert x ^ y == 1
        xx, yy = F.product(y, F.power(x, -1)), F.power(x, -1)
        h = next(j for j in (1, 2) if (F.power(x, 2**j), F.power(y, 2**j)) == (xx, yy))
        derivative = F.product(x ^ y, F.power(x, -2))

        def action(u):
            return F.power(F.product(u, derivative), 2 ** (3 - h))

        directions = [u ^ action(u) for u in (1, 2, 4)]
        assert all(action(action(action(u))) == u for u in range(8))
        assert len(basis(directions)) == 2
        coefficients = []
        for k in range(3):
            value = 0
            for i in range(1, g + 1, 3):
                w = [i, i, i]
                w[k] = p - 2 * i
                value ^= F.product(F.power(x, w[0] - 1), F.power(y, w[1] - p))
            coefficients.append(value)

        def image(u):
            return sum(
                F.traces[F.product(u, v)] << k for k, v in enumerate(coefficients)
            )

        assert len(basis([image(u) for u in directions])) == 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    possible = []
    for residue in range(1, 420):
        if gcd(residue, 420) > 1:
            continue
        p = residue if residue >= 11 else residue + 420
        left = survivors(p)
        assert survivors(p + 420) == left
        if left:
            possible.append(residue)
    assert possible == [1, 43, 71, 113, 211, 253, 281, 323, 337]
    for r in (71, 113, 281, 323):
        assert survivors(r) == [(2, 5), (3, 6)] and r % 42 == 29
    deep_cyclic_test()
    print("Surviving inert cubic classes modulo 420", possible)
    print("Among exponents 5 modulo 6", [r for r in possible if r % 6 == 5])
