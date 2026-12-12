"""Check the quarter-parameter determinant by exact matrices and interpolation."""

from math import factorial
from random import Random

from flint import fmpq_mat as M
from half_window import Q, R, columns, graph


def ord2(q):
    assert q

    def v(i):
        i = abs(int(i))
        return (i & -i).bit_length() - 1

    return v(q.p) - v(q.q)


def differentiated_graph(n):
    # D=(1-u^3)d/du in the variable u. Compute E^(r)(0) over Z.
    u = R([0, 1])
    P = u
    H = graph(n)
    for r in range(2, 3 * n + 3):
        P = (1 - u**3) * P.derivative()
        if r >= 6:
            assert all(int(P[i]) % 4 == 0 for i in (0, 1))
            assert all(int(P[i]) % 2 == 0 for i in (2, 3))
        if r % 3 == 2:
            i = (r - 2) // 3
            assert H[i] == Q(2 * int(P[0]), 3 ** (3 * i) * factorial(r))
            if i > 0:
                assert ord2(8**i * H[i]) >= 2 + (i % 2 if i > 1 else 0)
    return n


def direct(B, a, m, D, interpolate):
    n = 2 * a + 1
    V = columns(B, m, n, D)
    raw = M([[v[n - k] for v in V] for k in range(a + 1)])
    assert ord2(raw.det()) == -3 * (a + 1) * (a + 2) // 2
    if not interpolate:
        return 0
    plain = columns(B, 0, n)
    nodes = [n - 2 * j for j in range(a + 1)]
    # Divide the rows by their unperturbed first-row entry, then correct
    # for the shift in powers of eight. Solve in the falling factorial basis.
    normalized = M(
        [
            [v[n - k] / (plain[j][n] * 8**k) for j, v in enumerate(V)]
            for k in range(a + 1)
        ]
    )
    basis = M(
        [
            [factorial(y) // factorial(y - k) if y >= k else 0 for y in nodes]
            for k in range(a + 1)
        ]
    )
    C = normalized * basis.inv()
    for i in range(a + 1):
        for j in range(a + 1):
            value = C[i, j] - int(i == j)
            assert not value or ord2(value) >= 1
    return (a + 1) ** 2


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng = Random(20831)
    print("graph coefficients", differentiated_graph(110))
    total = count = 0
    t = R([0, 1])
    for B in (-83, -39, -7, -1, 1, 5, 29, 87):
        for a in (*range(14), 18, 23, 32, 41):
            m = rng.randrange(0, 2 * a + 3)
            D = R([1] + [rng.randrange(-20, 21) for _ in range(rng.randrange(8))])
            total += direct(B, a, m, D, a < 14)
            total += direct(B, a, m, (1 + t) ** m, False)
            count += 2
    print("determinants and interpolation entries", count, total)


if __name__ == "__main__":
    run()
