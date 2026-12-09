"""Compare rational divisor logarithms with local jets on F_29/S_3."""

import sys
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np
from flint import nmod_poly
from secants import cutoff
from thirteen import Ring

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "twentynine"))
from quotient_jets import distributions, equation_and_forms, jet_rows, shu_rank_bound

P = 29
G_POLYNOMIAL = (1, -1, 1)
# Cusp shifts at depth one, and depth-two signatures of G and the two free lifts.
EXPECTED = {
    2: (19, 26, 11087, 9839, 4930),
    3: (1, 19, 9075, 11940, 6575),
    4: (12, 25, 9313, 15001, 13734),
    8: (13, 27, 13875, 5389, 15083),
}


def free_lifts(modulus):
    equation, _ = equation_and_forms(P)
    ring = Ring((1, 0, 1), modulus)
    for s, u in product(range(0, modulus, 2), range(1, modulus, 2)):
        if equation(s, u, u) % modulus:
            continue
        roots = ring.roots([-u, u, -s, 1])
        assert len(roots) == 3
        polynomial = [1]
        residues = set()
        for a, b, c in permutations(roots):
            x = ring.mul(ring.neg(a), ring.power(c, -1))
            y = ring.mul(ring.neg(b), ring.power(c, -1))
            t = ring.power(x, P)
            assert ring.add(t, ring.power(y, P)) == 1
            residues.add(ring.red(t))
            new = [0, *polynomial]
            for i, coefficient in enumerate(polynomial):
                new[i] = ring.sub(new[i], ring.mul(t, coefficient))
            polynomial = new
        assert len(residues) == 6 and all(x < modulus for x in polynomial)
        yield s, u, tuple(polynomial)


def bits(values):
    return int.from_bytes(np.packbits(values, bitorder="little").tobytes(), "little")


class BinaryBasis:
    """Echelon columns, with the indices of the original columns forming each pivot."""

    def __init__(self):
        self.pivots = {}

    def reduce(self, column, indices=0):
        while column:
            pivot = column.bit_length() - 1
            if pivot not in self.pivots:
                break
            earlier, combination = self.pivots[pivot]
            column ^= earlier
            indices ^= combination
        return column, indices

    def add(self, column, indices=0):
        column, indices = self.reduce(column, indices)
        if column:
            self.pivots[column.bit_length() - 1] = column, indices
            return 0
        return indices


def branch_power(r, modulus, polynomial, order, field_degree):
    t = nmod_poly([0, 1], modulus)
    denominator = nmod_poly(list(polynomial), modulus) ** order
    exponent = (2**field_degree - 1) * 2 ** ((order - 1).bit_length()) * (modulus // 2)
    rhs = t * (1 - t) ** r
    v = rhs.pow_mod(pow(P, -1, exponent), denominator)
    inverse = (1 - t).pow_mod(exponent - 1, denominator)
    assert (v.pow_mod(P, denominator) - rhs) % denominator == 0
    assert ((1 - t) * inverse) % denominator == 1
    return denominator, v, inverse


def binary_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def relation(r, modulus, cusp, order, field_degree, polynomial, depth):
    """Lift a principal relation through the penultimate level, recording its section."""
    den, v, inverse = branch_power(r, modulus, polynomial, order, field_degree)
    size = den.degree()
    den_array = np.array(list(den)[:-1], dtype=np.uint8)
    basis = BinaryBasis()
    kernel = []
    columns = []
    monomials = []
    for j in range(P):
        h = r * j // P
        fj = (v.pow_mod(j, den) * inverse.pow_mod(h, den)) % den
        column = np.zeros(size, dtype=np.uint8)
        column[: len(fj)] = list(fj)
        i = 0
        while P * i + (r + 1) * j - P * h <= size + cusp:
            if P * i + j >= cusp:
                index = len(columns)
                columns.append(column)
                monomials.append((i, j))
                dependency = basis.add(bits(column % 2), 1 << index)
                if dependency:
                    kernel.append(dependency)
            # Multiplication by t modulo the monic support polynomial.
            leading = column[-1]
            shifted = np.empty_like(column)
            shifted[0] = 0
            shifted[1:] = column[:-1]
            column = (shifted - leading * den_array) % modulus
            i += 1
    assert len(kernel) == 1
    coefficients = {}
    error = np.zeros(size, dtype=np.uint8)
    for i in binary_indices(kernel[0]):
        coefficients[monomials[i]] = 1
        error += columns[i]
    level = 2
    while level < modulus:
        assert not np.any(error % level)
        residual, lift = basis.reduce(bits((error // level) % 2))
        if residual:
            break
        for i in binary_indices(lift):
            key = monomials[i]
            coefficients[key] = coefficients.get(key, 0) + level
            error += level * columns[i]
        level *= 2
    assert level == 2**depth
    return coefficients


def weights(r):
    return [
        (j, (P - j, P - (r * j % P), j + (r * j % P) - P))
        for j in range(1, P)
        if j + (r * j % P) > P
    ]


def signature(r, level, shift, field_degree, polynomial, precision=2):
    """Pair the formal Picard class with the canonical basis by residues."""
    modulus = (2**level) * precision
    order = 565 * 2 ** (level - 1)
    cusp = (2 ** (level - 1) * shift) % P
    coefficients = relation(r, modulus, cusp, order, field_degree, polynomial, level)
    full, v, inverse = branch_power(r, modulus, polynomial, 2 * order, field_degree)
    den = nmod_poly(list(polynomial), modulus) ** order
    section = nmod_poly([], modulus)
    for j in range(P):
        terms = [
            coefficients.get((i, j), 0) for i in range((den.degree() + cusp) // P + 1)
        ]
        fj = (v.pow_mod(j, full) * inverse.pow_mod(r * j // P, full)) % full
        section = (section + nmod_poly(terms, modulus) * fj) % full
    quotient, remainder = divmod(section, den)
    assert all(int(a) % (2**level) == 0 for a in remainder)

    def truncate(f):
        return nmod_poly([int(c) % precision for c in f], precision)

    den = truncate(den)
    unit_exponent = (
        (2**field_degree - 1) * 2 ** ((order - 1).bit_length()) * (precision // 2)
    )

    def unit_inverse(f):
        inverse = f.pow_mod(unit_exponent - 1, den)
        assert (f * inverse) % den == 1
        return inverse

    error = nmod_poly([int(c) // (2**level) for c in remainder], precision)
    numerator = (unit_inverse(truncate(quotient)) * error) % den
    v_inverse = unit_inverse(truncate(v) % den)
    t = nmod_poly([0, 1], precision)
    values = []
    for j, _ in weights(r):
        residue = (
            numerator * (1 - t).pow_mod(r * j // P, den) * v_inverse.pow_mod(j, den)
        ) % den
        values.append(int(residue[den.degree() - 1]))
    return sum(z << i for i, z in enumerate(values)) if precision == 2 else values


def doubled_signature(r, digit):
    """Dual Cartier plus the identity on the first formal digit."""
    indices = [j for j, _ in weights(r)]
    result = digit
    for i, j in enumerate(indices):
        if j % 2 or (r * j // P) % 2:
            half = (j + (j % 2) * P) // 2
            result ^= ((digit >> indices.index(half)) & 1) << i
    return result


def jets(r, length):
    equation, _ = equation_and_forms(P)
    s, b, c = equation.context().gens()
    complete = [s**0, s, s * s - b]
    for _ in range(3, P):
        complete.append(s * complete[-1] - b * complete[-2] + c * complete[-3])
    forms = []
    for _, weight in weights(r):
        a, m, n = sorted(weight)
        i, j = n - a - 2, m - a - 1
        schur = complete[i] * complete[j]
        if j:
            schur -= complete[i + 1] * complete[j - 1]
        forms.append(c ** (a - 1) * schur)
    result = []
    for index, pt in enumerate([(0, 1, 0), (0, 0, 1), (1, 0, 1)]):
        eq, fs = equation, forms
        if index == 2:
            eq = equation.compose(b, c, c)
            fs = [f.compose(b, c, c) for f in forms]
            # In the (s,u,u) chart, s'(1)=0 and (u / N_s)'(1)=1 mod two.
            assert eq.derivative(1)(*pt) % 2 and not eq.derivative(2)(*pt) % 2
            assert not eq.derivative(1).derivative(2)(*pt) % 2
        rows = jet_rows(eq, {r: fs}, pt, length, 2)[r]
        result.append([sum(z << i for i, z in enumerate(row)) for row in rows])
    return result


def independent(rows):
    basis = BinaryBasis()
    for row in rows:
        basis.add(row)
    return len(basis.pivots) == len(rows)


def free_differentials(r, length):
    """True differential coefficients in the coarse parameter at u=1 modulo four."""
    from eleven import power

    eq, _ = equation_and_forms(P)
    s, b, c = eq.context().gens()
    complete = [s**0, s, s * s - b]
    for _ in range(3, P):
        complete.append(s * complete[-1] - b * complete[-2] + c * complete[-3])
    u = nmod_poly([1, 1], 4)
    dep = nmod_poly([], 4)

    def evaluate(form):
        value = nmod_poly([], 4)
        for (i, j, k), coefficient in form.terms():
            value += int(coefficient) * (
                power(dep, i, length) * power(u, j + k, length)
            ).truncate(length)
        return value

    for _ in range(4):
        dep -= (
            evaluate(eq) * evaluate(eq.derivative(0)).inverse_series_trunc(length)
        ).truncate(length)
    assert not evaluate(eq)
    unit = (u * evaluate(eq.derivative(0)).inverse_series_trunc(length)).truncate(
        length
    )
    forms = []
    for _, weight in weights(r):
        a, m, n = sorted(weight)
        i, j = n - a - 2, m - a - 1
        schur = complete[i] * complete[j]
        if j:
            schur -= complete[i + 1] * complete[j - 1]
        inversions = sum(
            weight[i] > weight[j] for i in range(3) for j in range(i + 1, 3)
        )
        sign = (-1) ** (weight[2] + inversions)
        f = (sign * unit * evaluate(c ** (a - 1) * schur)).truncate(length)
        forms.append([int(f[i]) for i in range(length)])
    return np.array(forms, dtype=int).T


def check_four_free(shift, known, digits):
    rows = free_differentials(2, 4)
    g = np.array(signature(2, 3, shift, 2, G_POLYNOMIAL, 4))
    assert bits(g % 2) == known
    for zs in combinations_with_replacement((0, 2, 4, 6), 4):
        e1 = sum(zs)
        e2 = sum(a * b for a, b in combinations(zs, 2))
        e3 = sum(a * b * c for a, b, c in combinations(zs, 3))
        if e1 % 4 == 0:
            third = rows[2] + (3 * e1 // 4) * rows[3]
            for digit in {digits[(1 + z) % 4] for z in zs}:
                assert independent(
                    [
                        known,
                        digit,
                        bits(rows[0] % 2),
                        bits(rows[1] % 2),
                        bits(third % 2),
                    ]
                )
            continue
        vectors = [
            g,
            rows[0] + (e3 // 4) * rows[3],
            rows[1] - (e2 // 2) * rows[3],
            2 * rows[2] + (3 * e1 // 2) * rows[3],
        ]
        basis = BinaryBasis()
        relations = [
            v
            for i, row in enumerate(vectors)
            if (v := basis.add(bits(row % 2), 1 << i))
        ]
        assert len(relations) == 1
        even = sum(vectors[i] for i in binary_indices(relations[0]))
        assert not np.any(even % 2)
        basis.add(bits((even // 2) % 2))
        assert len(basis.pivots) == 4
        assert all(basis.reduce(digit)[0] for digit in digits.values())


def verify(r):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    shift_g, shift_d, known, d1, d3 = EXPECTED[r]
    assert shu_rank_bound(P, r) == (6 if r == 2 else 5)
    assert signature(r, 2, shift_g, 2, G_POLYNOMIAL) == known
    assert doubled_signature(r, signature(r, 1, shift_g, 2, G_POLYNOMIAL)) == known
    digits = {1: d1, 3: d3}
    for modulus in (4, 8):
        lifts = list(free_lifts(modulus))
        assert len(lifts) == modulus // 2
        assert {u for _, u, _ in lifts} == set(range(1, modulus, 2))
        for _, u, poly in lifts:
            digit = signature(r, 1 if modulus == 4 else 2, shift_d, 3, poly)
            if modulus == 4:
                digit = doubled_signature(r, digit)
            assert digit == digits[u % 4]
    # Extras count rational points beyond the cusp and cube-root orbits.
    max_extra = {2: 4, 3: 2, 4: 3, 8: 3}[r]
    tables = jets(r, max(cutoff(m) for m in range(max_extra + 1)))
    for extra in range(1, max_extra + 1):
        for occupied in (False, True):
            for case in distributions(extra - int(occupied), 3):
                if case[2] and not occupied:
                    continue
                rows = [
                    row for m, table in zip(case, tables) for row in table[: cutoff(m)]
                ]
                for free_digit in digits.values() if occupied else [0]:
                    anchors = [known, free_digit] if occupied else [known]
                    if independent(anchors + rows):
                        continue
                    assert r == 2 and case == (0, 0, 3)
                    if free_digit == d1:
                        check_four_free(shift_g, known, digits)
    print("r =", r, "verified rational rank at least 1 + k up to k =", max_extra)


if __name__ == "__main__":
    for r in (2, 3, 4, 8):
        verify(r)
