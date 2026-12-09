"""Local unit coordinates at 29 and the complete split-prime sieve at 59."""

from itertools import product
from math import prod

import numpy as np
from flint import fmpz_poly, nmod_mat, nmod_poly
from octic_equation import local_shapes, lucas_polynomial

P = 29
Q = 59


def circular_units():
    """Return (2-zeta^i-zeta^-i)/s as integral polynomials in s."""
    t = fmpz_poly([0, 1])
    previous, current = fmpz_poly([2]), 2 - t
    units = []
    for i in range(1, 15):
        units.append((2 - current) // t)
        previous, current = current, (2 - t) * current - previous
    return units


def unit_log(coefficients):
    """Principal-unit logarithm in F_29[t]/t^14, omitting its zero constant."""
    t = nmod_poly([0, 1], P)
    f = nmod_poly([int(a) for a in coefficients], P)
    v = f * pow(int(f[0]), -1, P) - 1
    power = nmod_poly([1], P)
    total = nmod_poly([], P)
    for k in range(1, 14):
        power = power * v % (t**14)
        total += power * ((-1) ** (k + 1) * pow(k, -1, P))
    return [int(total[k]) for k in range(1, 14)]


def conjugates(q, root):
    assert root != 1 and pow(root, P, q) == 1
    s = [(2 - pow(root, j, q) - pow(root, -j, q)) % q for j in range(1, 15)]
    assert len(set(s)) == 14 and 0 not in s
    return s


def split_reductions(s, unit_values, constant):
    """All degree-at-most-eight S with given constant and admissible evaluations."""
    q = Q
    points = np.array(s, dtype=np.int64)
    # An invertible Vandermonde system recovers the eight unknown coefficients.
    eval_rows = np.array([[pow(x, k, q) for k in range(1, 9)] for x in s])
    basis = nmod_mat(eval_rows[:8].tolist(), q)
    inverse = np.array(basis.inv().tolist(), dtype=np.int64)
    permitted = np.array(unit_values, dtype=np.int64)
    first = np.array(list(product((-1, 0, 1), repeat=8)), dtype=np.int64)
    tail = ((first * permitted[:8] - constant) @ inverse.T) % q
    values = (tail @ eval_rows[8:].T + constant) % q
    ratios = values * np.array([pow(int(a), -1, q) for a in permitted[8:]]) % q
    tail = tail[np.all((ratios == 0) | (ratios == 1) | (ratios == q - 1), axis=1)]
    # Check the six untouched evaluations by the original 29th-power criterion.
    for row in tail:
        y = np.full(14, constant, dtype=np.int64)
        for k, coefficient in enumerate(row, 1):
            y = (y + coefficient * np.array([pow(int(x), k, q) for x in points])) % q
        assert all(
            a == 0 or pow(int(a) * pow(int(b), -1, q), 2, q) == 1
            for a, b in zip(y, permitted, strict=True)
        )
    return [tuple(map(int, row)) for row in tail]


def residue_classes():
    lucas = lucas_polynomial()
    units = circular_units()
    s = conjugates(Q, 4)
    t = fmpz_poly([0, 1])
    phi = fmpz_poly([1] * 29)
    s_exact = 2 - t - t**28
    reciprocal = fmpz_poly(list(reversed(lucas.coeffs())))
    acc = fmpz_poly([])
    for c in reversed(reciprocal.coeffs()):
        acc = (acc * s_exact + c) % phi
    assert acc == 0 and reciprocal.degree() == 14 and reciprocal[14] == 1
    assert all(int(reciprocal(x)) % Q == 0 for x in s)
    matrix = nmod_mat([unit_log(unit.coeffs()) for unit in units[1:]], P)
    assert int(matrix.det()) == 27
    inverse = matrix.inv()
    reductions = []
    for poles in range(9):
        # Padding by U^poles embeds all finite shapes in the degree-eight list.
        for shape in local_shapes(lucas):
            if any(shape[i] for i in range(poles)):
                continue
            coefficients = [int(shape[i]) for i in range(8, poles - 1, -1)]
            coordinates = nmod_mat([unit_log(coefficients)], P) * inverse
            exponents = [int(c) for c in coordinates.tolist()[0]]
            values = [
                pow(x, poles, Q)
                * prod(
                    pow(int(unit(x)), c, Q)
                    for unit, c in zip(units[1:], exponents, strict=True)
                )
                % Q
                for x in s
            ]
            constant = pow(P, -2 * poles, Q)
            normalized = split_reductions(s, values, constant)
            zero_constant = [v for v in split_reductions(s, values, 0) if any(v)]
            reductions.append(
                (poles, tuple(coefficients[1:]), normalized, zero_constant)
            )
    return reductions


def check_classes():
    t = fmpz_poly([0, 1])
    classes = residue_classes()
    kept = 0
    for poles, shape, normalized, zero in classes:
        expected = {
            tuple(int(((1 - t) ** b)[k]) % P for k in range(1, 9 - poles)): b
            for b in range(9 - poles)
        }
        if shape not in expected:
            assert not normalized and not zero
            continue
        b = expected[shape]
        reduced = t**poles * (1 - t) ** b
        positive = tuple(int(reduced[k]) % Q for k in range(1, 9))
        negative = tuple(-a % Q for a in positive)
        if poles:
            assert not normalized and set(zero) == {positive, negative}
        else:
            assert normalized == [positive] and not zero
        kept += 1
    assert kept == 45 and len(classes) == 62
    return kept


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(check_classes(), "cusp and unit patterns survive the two local tests")
