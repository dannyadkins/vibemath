"""Test for a kernel vector with a unit coordinate over Z/2^k."""

import numpy as np


def has_primitive_kernel(rows, modulus):
    """Eliminate unit pivots. An all-even remaining matrix descends one level."""
    matrix = np.asarray(rows, dtype=np.int64) % modulus
    while matrix.shape[1]:
        pivots = np.argwhere(matrix % 2)
        if not len(pivots):
            if modulus == 2:
                return True
            matrix //= 2
            modulus //= 2
            continue
        row, column = pivots[0]
        matrix[[0, row]] = matrix[[row, 0]]
        matrix[:, [0, column]] = matrix[:, [column, 0]]
        inverse = pow(int(matrix[0, 0]), -1, modulus)
        matrix = (matrix[1:, 1:] - inverse * matrix[1:, :1] * matrix[:1, 1:]) % modulus
    return False
