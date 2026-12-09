"""Test all rational logarithm spaces allowed by a degree-19 point on F_29."""

from itertools import combinations, product

import numpy as np
from flint import nmod_poly

import rank29
from nineteen29 import LAST_DISK, cyclic_columns, evaluate, preimages, sieve
from quadratic29 import quadratic_supports


def span(vectors):
    result = {0}
    for vector in vectors:
        result |= {value ^ vector for value in result}
    return result


def binary_digit(values):
    return sum((int(value) % 2) << i for i, value in enumerate(values))


def candidate_spaces(deep, rows, direction, known, anchors):
    planes = {}
    common = None
    for mask in (3, 5, 6):
        target = sum(direction << (14 * k) for k in rank29.binary_indices(mask))
        lifts = preimages(deep, target)
        assert len(lifts) == 4
        for lift in lifts:
            images = [evaluate(row, lift) for row in rows]
            differences = span([image ^ images[0] for image in images[1:]])
            assert len(differences) == 4
            if common is None:
                common = differences
            assert differences == common
            for anchor in anchors:
                plane = span([known, anchor, *differences])
                assert len(plane) == 16 and plane & set(anchors) == {anchor}
                assert planes.setdefault(anchor, plane) == plane
    assert all(len(a & b) == 8 for a, b in combinations(planes.values(), 2))
    print("Common difference space:", sorted(common))
    return planes


def check_double_free(planes, known, free_digit, shift_g):
    forms = rank29.free_differentials(2, 8)
    global_log = np.array(rank29.signature(2, 3, shift_g, 2, rank29.G_POLYNOMIAL, 4))
    assert binary_digit(global_log) == known
    constant = np.array([2 * ((free_digit >> i) & 1) for i in range(14)])
    for e, f in product(range(4), repeat=2):
        lin = nmod_poly([0, e, -f], 4)
        counts = lin + lin**2 + 2 * lin**4
        log = constant + 565 * sum(int(counts[n]) * forms[n - 1] for n in range(1, 9))
        digit = binary_digit(log)
        for plane in planes.values():
            if digit in plane:
                assert digit in (0, known)
                adjusted = log - global_log if digit else log
                assert binary_digit(adjusted) == 0
                assert binary_digit(adjusted // 2) not in plane


def check_symmetric_square(planes, raw_lifts, free_digits):
    cusp, standard, _ = rank29.jets(2, 2)
    def double(digit):
        return rank29.doubled_signature(2, digit)

    quadratic_rows = [raw_lifts[0] ^ raw_lifts[i] for i in (1, 2)]
    assert raw_lifts[3] == raw_lifts[0] ^ quadratic_rows[0] ^ quadratic_rows[1]
    for anchor, plane in planes.items():
        for rows in (cusp, standard, [cusp[0], standard[0]]):
            for digits in (rows, list(map(double, rows))):
                tangent = span(digits)
                assert len(tangent) == 4 and tangent & plane == {0}
        for center, row in product(free_digits, (cusp[0], standard[0])):
            assert {center, center ^ double(row)}.isdisjoint(plane)
        assert {double(digit) for digit in raw_lifts} & plane == {anchor}
        tangent = span(quadratic_rows)
        assert len(tangent) == 4 and tangent & plane == {0}


def check_degree_nineteen_pairs(deep, rows, direction, planes):
    allowed_h = sieve.basis(direction << (14 * k) for k in range(3))
    for plane in planes.values():
        allowed_a = sieve.basis(plane)
        columns = []
        for j, h in enumerate(deep):
            a = sum(sieve.remainder(row[j], allowed_a) << (14 * i)
                    for i, row in enumerate(rows))
            columns.append(a | (sieve.remainder(h, allowed_h) << 84))
        kernel = preimages(columns, 0)
        assert set(kernel) == {0, 0x33326, 0x475c3, 0x746e5}
        for vector, mask in ((0, 0), (0x33326, 6), (0x475c3, 3), (0x746e5, 5)):
            target = sum(direction << (14 * k) for k in rank29.binary_indices(mask))
            assert evaluate(deep, vector) == target


def verify():
    deep = [v for pt, m in LAST_DISK for v in sieve.columns(pt, m, False)]
    rows = cyclic_columns(2)
    direction = sieve.selmer_line()
    assert direction == 8790
    shift_g, shift_u, known, free_1, free_3 = rank29.EXPECTED[2]
    free_digits = [free_1, free_3]
    for _, u, poly in rank29.free_lifts(4):
        raw = rank29.signature(2, 1, shift_u, 3, poly)
        assert rank29.doubled_signature(2, raw) == free_digits[u // 2]
    raw_lifts = [rank29.signature(2, 1, 24, 4, poly) for poly in quadratic_supports()]
    anchors = [rank29.doubled_signature(2, raw) for raw in raw_lifts]
    assert anchors == [9812, 7519, 3640, 13619]
    planes = candidate_spaces(deep, rows, direction, known, anchors)
    check_symmetric_square(planes, raw_lifts, free_digits)
    check_double_free(planes, known, free_1, shift_g)
    check_degree_nineteen_pairs(deep, rows, direction, planes)
    print("Four logarithm spaces, seven symmetric-square disks and")
    print("the common two-dimensional degree-19 tangent kernel verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
