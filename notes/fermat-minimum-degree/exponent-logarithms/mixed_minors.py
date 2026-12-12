"""Check the four-row mixed systems using square integer minors."""

from math import factorial, gcd
from random import Random
from flint import nmod_mat, fmpz_mat
from mixed import block


def matrix(m):
    J, C, phi = block(m, four=True)
    assert all(len({phi[i] for i, x in enumerate(v) if x}) == 1 for v in J)
    # Discard rows carrying the last few single-entry sixth-root columns.
    drop = set()
    for v in reversed(J):
        support = [i for i, x in enumerate(v) if x and i not in drop]
        if len(support) == 1:
            drop.update(support)
    J = [v for v in J if any(x and i not in drop for i, x in enumerate(v))]
    b = m // 2
    return [
        [v[i] for v in J]
        + [0] * (a * b)
        + [v[i] for v in C[:b]]
        + [0] * ((2 - a) * b)
        + [v[i] for v in C[b:]]
        for i, a in enumerate(phi)
        if i not in drop
    ]


def ranktest(m):
    rows = matrix(m)
    rng = Random(m)
    k, n = len(rows), len(rows[0])
    rem = 0
    for it in range(1, 17):
        order = list(range(k))
        rng.shuffle(order)
        rr, rank = nmod_mat([rows[i] for i in order], 65537).transpose().rref()
        assert rank == n, (rank, n)
        idx = []
        c = 0
        for i in range(n):
            while rr[i, c] == 0:
                c += 1
            idx.append(order[c])
            c += 1
        det = fmpz_mat([rows[i] for i in idx]).det()
        assert det % 65537
        rem = gcd(rem, int(det))
        fac = gcd(rem, factorial(500))
        while fac != 1:
            rem //= fac
            fac = gcd(rem, fac * fac)
        print(m, k, n, it, rem.bit_length(), flush=True)
        if rem == 1:
            return it
    raise ValueError((m, rem.bit_length()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    import sys

    for m in (map(int, sys.argv[1:]) if sys.argv[1:] else range(1, 64, 2)):
        ranktest(m)
