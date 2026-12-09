"""Periodic first Kummer test at the two inert cubic Fermat residues."""

from functools import cache
from itertools import product
from math import gcd
from flint import fmpz_mat, fmpz_poly, nmod_poly


def mod4(bits):
    return nmod_poly([(bits >> j) & 1 for j in range(3)], 4)


@cache
def projection_norms(prime_mod_14, x0, digit):
    """Q(T) = norm(1+tT) for the three projections in the unramified cubic ring."""
    modulus = nmod_poly([1, 1, 0, 1], 4)
    x = mod4(x0) + 2 * mod4(digit)
    y = pow(-1 - pow(x, prime_mod_14, modulus), pow(prime_mod_14, -1, 14), modulus)
    assert (
        pow(x, prime_mod_14, modulus) + pow(y, prime_mod_14, modulus) + 1
    ) % modulus == 0
    xyz = (x, y, nmod_poly([1], 4))
    basis_root = nmod_poly([0, 1], 4)
    norms = []
    for k in range(3):
        t = -(xyz[(k + 1) % 3] * xyz[(k + 2) % 3] * pow(xyz[k], 12, modulus)) % modulus
        columns = []
        for _ in range(3):
            columns.append([int(t[i]) for i in range(3)])
            t = t * basis_root % modulus
        char = fmpz_mat(columns).transpose().charpoly()
        norms.append(tuple(((-1) ** j * int(char[3 - j])) % 4 for j in range(4)))
    return norms


@cache
def series_data(norm, k):
    x = fmpz_poly([0, 1])
    Q = fmpz_poly(list(norm))
    G, rem = divmod(Q(x * x) - Q * Q, fmpz_poly([2]))
    assert not rem and G[0] == 0
    t = nmod_poly([0, 1], 2)
    q = nmod_poly(list(norm), 2)
    assert (1 + t**7) % q == 0 and q.degree() == 3 and q(1) == 1
    numerator = nmod_poly([int(c) for c in G.coeffs()], 2)
    # Multiply each series by 1+T^210. Its coefficients repeat every 210
    # for positive indices (including zero for the strictly proper shifts).
    den = q * q * (1 + t**k) ** 2
    mult, rem = divmod(1 + t**210, den)
    assert not rem
    base = numerator * t**k * (1 + t**k) * mult
    shift0 = numerator * t**k * mult
    shift1 = numerator * (1 + t**k) * mult
    assert base.degree() <= 210 and max(shift0.degree(), shift1.degree()) < 210
    return base, shift0, shift1


def symbols(norm, p):
    bits = []
    for k in (1, 3, 5):
        base, square, linear = series_data(norm, k)
        r = p % 210
        ordinary = int(base[r]) ^ (int(base[210]) if r == 0 else 0)
        if k in (1, 3):
            bits.append(ordinary)
        h = (p + k) // 2
        r = (p - h) % 210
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
