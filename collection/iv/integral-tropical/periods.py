"""Finite checks for the symmetric-period example in Section 5.

Use the monomial bases of exterior powers. Build the wave one column at
a time, testing independent symmetric entries. Check the primitive diagonal
sum over the integers and find a lower bound on rank by elimination mod 2.
This checks equation (1) in examples. It does not check cycle realization.
"""

if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")

from collections import defaultdict
from itertools import combinations, product


def check(n, p):
    labels = tuple(combinations(range(n), p))
    rows = {}
    pivots = {}
    diagonal = defaultdict(int)
    for periods, tangents in product(labels, repeat=2):
        column = 0
        for pos, i in enumerate(periods):
            remaining = periods[:pos] + periods[pos + 1 :]
            for j in range(n):
                if j in tangents:
                    continue
                wedge_sign = sum(x < j for x in tangents)
                expanded = tuple(sorted(tangents + (j,)))
                parameter = (min(i, j), max(i, j))
                row = (remaining, expanded, parameter)
                if periods == tangents:
                    diagonal[row] += (-1) ** (pos + wedge_sign)
                column ^= 1 << rows.setdefault(row, len(rows))
        while column:
            pivot = column.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = column
                break
            column ^= pivots[pivot]
    assert not any(diagonal.values())
    assert len(pivots) + 1 == len(labels) ** 2
    print(
        f"n={n} p={p} columns={len(labels)**2} rank={len(pivots)} primitive diagonal kernel verified"
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for dimension in range(1, 8):
        for degree in range(dimension + 1):
            check(dimension, degree)
