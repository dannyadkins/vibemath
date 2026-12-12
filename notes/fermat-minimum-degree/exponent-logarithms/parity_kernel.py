"""Check the conjugated parity calculation over the rationals."""

from flint import fmpq_mat as M

from half_window import columns
from quarter_det import ord2


def shift_matrix(B, n):
    # Include odd input columns to determine the triangular conjugation.
    sets = [columns(B, 0, n), columns(B - 6, 0, n)]
    return M(
        [
            [
                sets[j % 2][j // 2][i - j % 2] * 8 ** (i - j) if i >= j else 0
                for j in range(n + 1)
            ]
            for i in range(n + 1)
        ]
    )


def kernel(B, n):
    T = shift_matrix(B, n)
    L = M(
        [[T[i, j] * int((i - j) % 2 == 1) for j in range(n + 1)] for i in range(n + 1)]
    )
    K = L * T.inv()
    assert K * T == L
    for i in range(n + 1):
        assert K[i, i] == 0
        for j in range(i):
            k = i - j
            error = K[i, j] - int(k.bit_count() == 1)
            assert not error or ord2(error) > 0
    return K


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    entries = moves = 0
    for B in [-57, -27, -11, -5, -1, 1, 3, 11, 21, 39, 81]:
        n = 63
        K = kernel(B, n)
        entries += n * (n + 1) // 2
        for s in range(1, 6):
            # Vary the row by a multiple of 2^s and compare the same lag.
            for i in range(1, n + 1 - 2**s):
                for j in range(i):
                    e = K[i + 2**s, j + 2**s] - K[i, j]
                    assert not e or ord2(e) >= s
                    moves += 1
    print("residues and congruences", entries, moves)


if __name__ == "__main__":
    run()
