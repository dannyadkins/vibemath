"""The depth jump and standard-disk matrices for the first irregular exponent."""

from flint import nmod_mat, fmpq
from certificate import block, high_cusp, wild, orbits
from fourth import deep, standard_pair
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "cyclotomic-reduction"))
from irregular_orbits import certificate as symmetry


def check():
    p, d = 37, 29
    assert [
        i for i in range(2, 36, 2) if int(fmpq.bernoulli(i).numerator) % p == 0
    ] == [32]
    assert symmetry(p) == ([3, 7], [(30, 1)])
    assert orbits(p) == [30]
    factors = []
    for r in range(1, 36):
        if not wild(p, r) or r in [1, 18, 35]:
            continue
        D = deep(p, r)
        G = standard_pair(p, r)
        assert D is not None and D[3] == 1
        V = [(x - y * G[3]) % p for x, y in zip(G, D)]
        assert not any(V[:7]) and V[7]
        defect = (V[8] - V[7] * D[4]) % p
        assert defect
        print(r, D[4], V[7], V[8], defect)
        factors.append(r)
    assert len(factors) == 30
    rows = [
        list(map(int, v))
        for r in factors
        for v in block(p, r, [d, d // 2, d // 3], d // 2)
    ]
    m = nmod_mat(rows, p)
    assert m.nrows() == 90 and m.ncols() == m.rank() == m.transpose().rref()[1] == 80
    tests = high_cusp(p, d, rows, 19, d, factors)
    assert tests == [(19, 24, 60, 60, 54), (25, 29, 78, 76, 71)]
    print("37: standard matrix", m.nrows(), m.ncols(), m.rank(), "large cusp", tests)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
