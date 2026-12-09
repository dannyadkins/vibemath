"""Kummer independence and the split-prime denominator restriction at exponent 29."""

from flint import nmod_mat

P = 29
INDICES = range(1, 15)


def index(j):
    residue = j % P
    assert residue != 0
    return min(residue, P - residue)


def residue_rank():
    """Fourteen places at 233 detect the thirteen cyclotomic-unit classes."""
    q = 233
    assert pow(2, P, q) == 1 and 2 % q != 1
    logs = {pow(2, i, q): i for i in range(P)}

    def t(j):
        return (2 - pow(2, j, q) - pow(2, -j, q)) % q

    rows = [
        [logs[pow(t(j * k) * pow(t(k), -1, q), 8, q)] for j in range(2, 15)]
        for k in INDICES
    ]
    return nmod_mat(rows, P).rank()


def kernel(k, cube_root):
    """Remove the common projective coordinate by differencing with the first row."""
    rows = []
    for j in INDICES:
        if j == k:
            continue
        coeff = [0] * 15
        coeff[index(k + j)] += 1
        coeff[index(k - j)] += 1
        if cube_root:
            for m, weight in ((6, -3), (1, -3), (3, 3), (2, 3)):
                coeff[index(m * j)] += weight
        else:
            coeff[j] -= 2
        rows.append(coeff[2:])  # v_1 = 0
    equations = [[a - b for a, b in zip(row, rows[0], strict=True)] for row in rows[1:]]
    basis, nullity = nmod_mat(equations, P).nullspace()
    assert nullity == 1
    return normalize([int(basis[i, 0]) for i in range(13)])


def normalize(vector):
    pivot = next(x % P for x in vector if x % P)
    return tuple(x * pow(pivot, -1, P) % P for x in vector)


def check():
    assert residue_rank() == 13
    cusp = {kernel(k, False) for k in INDICES}
    cube = {kernel(k, True) for k in INDICES}
    assert cusp == {normalize([j * j - 1 for j in range(2, 15)])}
    assert len(cube) == 14 and cusp.isdisjoint(cube)
    for directions, count in ((cusp, 29), (cube, 393), (cusp | cube, 421)):
        assert 1 + (P - 1) * len(directions) == count
    print(
        "Kummer rank 13; permitted vectors among 29^13: cusp 29, cube-root 393, union 421."
    )


if __name__ == "__main__":
    check()
