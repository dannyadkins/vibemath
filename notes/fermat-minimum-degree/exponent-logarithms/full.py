"""Checks for the coordinate-symbol expression through all even indices."""

from math import comb, factorial

from flint import fmpz

from derivative import constants, exceptional, inputs, inv, setup
from moments import M, N, bern, derivative_row, entry, table


def jacobi(p):
    # Independently compute J(r,s) using Teichmueller lifts.
    P = p - 1
    V = M([[pow(a, i, p * p) for a in range(1, p)] for i in range(2, P, 2)], p * p)
    Z = M([[pow(a + 1, i, p * p) for i in range(2, P, 2)] for a in range(1, p)], p * p)
    # nmod_mat takes a modulus here, not necessarily a prime. Use only products.
    V = M([[pow(int(v), p, p * p) for v in row] for row in V.tolist()], p * p)
    Z = M([[pow(int(v), p, p * p) for v in row] for row in Z.tolist()], p * p)
    W = V * Z
    for r in range(2, P, 2):
        for s in range(2, P, 2):
            t = int(W[r // 2 - 1, s // 2 - 1])
            if r + s < P:
                assert t == (-p * inv(comb(r + s, r), p)) % (p * p)
            elif r + s > P:
                assert (t + comb(s, P - r)) % p == 0
    return W


def coordinate(p, n, A, C, W):
    # Build the row before simplification. Work in the basis q_s = -A_j/s!.
    m = p + 1 - n
    P = p - 1
    acc = 0 * A[1]
    for s in range(2, P, 2):
        j = p - s
        r = (m - s) % P
        B = bern(p, r)
        # E/B = 1 + m*d. J has coefficient -(1+d)*B.
        J = -(B + (entry(p, n, j) - B) * inv(m, p)) % p
        c = -J * inv(factorial(m) * n, p) % p
        if s == m:
            t = -inv(m, p)
        else:
            v = int(W[r // 2 - 1, s // 2 - 1])
            lr = B * inv(r * factorial(r), p) % p
            if s < m:
                t = (v // p) * r * inv(m, p) * lr
            else:
                R = (C[p - r] + r - m * inv(2, p)) * inv(m, p) % p
                t = -v * lr * (inv(2, p) + R)
        acc += ((c - t * inv(factorial(s), p)) % p) * A[j]
    return (m * n * factorial(m) % p) * acc


def check(p):
    _, syms, _, _ = setup(p, [])
    extra = inputs(p, extra=True)
    T, A = table(p)
    W = jacobi(p)
    x = N([0, 1], p)
    d = T.degree()
    s = T // T.gcd(T.derivative())
    rev = T.reverse(degree=d)
    tr = d - x * rev.derivative() * rev.inverse_series_trunc(d)
    k = s.degree()
    rows = []
    skipped = []
    for n in range(6, p - 1, 2):
        try:
            c = constants(p, n, syms, extra)
        except AssertionError as err:
            assert (p, n) in {(139, 70), (211, 106)} and err.args == ((p, n, 3),)
            skipped.append(n)
            continue
        row = derivative_row(p, n, A, c)
        assert row == coordinate(p, n, A, c, W)
        assert not row[0]
        R = row % s
        assert not sum(int(R[i]) * int(tr[i]) for i in range(k)) % p
        rows.append([int(R[i]) for i in range(k)])
    assert M(rows, p).rank() == k - 1
    print("full", p, len(rows), k, k - 1, "omitted", skipped, flush=True)
    return len(rows), len(skipped)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    results = [
        check(p) for p in range(11, 235, 2) if fmpz(p).is_prime() and not exceptional(p)
    ]
    print(len(results), sum(u for u, v in results), sum(v for u, v in results))
