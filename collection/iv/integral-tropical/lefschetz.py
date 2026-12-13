"""Regression for the preliminary dimension test in section 10.

On the affine two-torus with horizontal translation and vertical shear k,
the first generator acts trivially. The second acts by pullback on
covectors. The cellular complex in exterior degree p has differentials
x -> (0, Nx), (x, y) -> -Nx, where N = B* - 1. Work over Q.
This tests dimensions, not the existence of a Lefschetz class.
"""

from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def rank(matrix):
    """Exact for a square matrix of order one or two."""
    if len(matrix) == 1:
        return int(matrix[0][0] != 0)
    (a, b), (c, d) = matrix
    return 2 if a * d != b * c else int(any((a, b, c, d)))


def dimensions(k):
    pullback = ((1, 0), (k, 1))
    (a, b), (c, d) = pullback
    exterior = [((1,),), pullback, ((a * d - b * c,),)]
    h = {}
    for p, matrix in enumerate(exterior):
        n = len(matrix)
        delta = [
            [entry - (i == j) for j, entry in enumerate(row)]
            for i, row in enumerate(matrix)
        ]
        r = rank(delta)
        for q, dim in enumerate((n - r, 2 * n - 2 * r, n - r)):
            h[p, q] = dim
    return h


def rectangular_blocks(h):
    d = 2
    return {
        (u, v): (h[d - v, d - u], h[u, v])
        for u, v in product(range(d + 1), repeat=2)
        if u + v <= d and h[d - v, d - u] != h[u, v]
    }


def test():
    for k in range(-10, 11):
        h = dimensions(k)
        assert all(h[p, q] == h[2 - p, 2 - q] for p, q in h)
        bad = rectangular_blocks(h)
        if k == 0:
            assert not bad
        else:
            # Matrix shapes are (rows, columns). Stop before determinants.
            assert bad == {(0, 1): (1, 2), (1, 0): (2, 1)}
    print("20 nonzero shears rejected before determinants, translation control passed")


if __name__ == "__main__":
    test()
