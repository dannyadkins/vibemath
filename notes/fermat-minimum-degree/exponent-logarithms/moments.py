"""Compare the first parameter derivative with a Bernoulli transform."""

from math import comb, factorial

from flint import fmpq, fmpz

from geometric import M, N, inv, vectors


def bern(p, r):
    b = fmpq.bernoulli(r)
    return int(b.numerator) * inv(int(b.denominator), p) % p


def entry(p, n, j):
    # coefficient of A_j in n times the uncorrected derivative
    r = (j + 1 - n) % (p - 1)
    if j < n - 1:
        c = 0
    elif r == 0:
        c = sum(inv(l, p) for l in range(1, j + 1))
    else:
        c = (comb(j, r) - 1) * inv(r, p)
    return bern(p, r) * (1 - (n - 1) * c) % p


def verify(p):
    X = N([0, 1], p)
    ell = N([0] + [inv(k, p) for k in range(1, p)], p)
    h = ell // (X * (1 - X))
    assert h.degree() == p - 3
    # X -> X/(X-1) is inversion in y=1-X
    v = X * (X - 1).xgcd(h)[1] % h
    assert not h.compose_mod(v, h)

    def pair(f):
        return f + f.compose_mod(v, h)

    B, Q, b = vectors(p, p - 2, h)
    z = X.xgcd(h)[1].pow_mod(p, h)
    J = list(range(1, p - 1, 2))
    A = {
        j: pair(N([0] + [pow(k, -j, p) for k in range(1, p)], p)(1 - X) * z % h)
        for j in J
    }
    assert not A[1]
    for j in J[1:]:
        assert pair(B[j]) == A[3] * (b[j] * inv(b[3], p) % p) - A[j]
    for n in range(4, p - 2, 2):
        cp = sum(b[i] * b[n - i] for i in range(3, n - 2, 2)) * inv(2 * b[3], p) % p
        lhs = (pair(Q[n]) - cp * A[3]) * n
        rhs = sum(A[j] * entry(p, n, j) for j in J)
        assert lhs == rhs, (p, n, lhs, rhs)
    return (p - 5) // 2


def invariant(p):
    g = p // 2
    d = (g - 1) // 3
    return N(
        [
            comb(g - i - 1, 2 * i) * inv(2 * i + 1, p) % p
            for i in reversed(range(d + 1))
        ],
        p,
    )


def table(p):
    # X = h^2 in F_p[X]/X^(g+1)
    g = p // 2
    T = invariant(p)
    z = N([0] + [2 * inv(factorial(2 * k), p) % p for k in range(1, g + 1)], p)
    v = (1 + z).inverse_series_trunc(g + 1)
    base = -3 * (z.derivative().mul_low(v, g)).integral()
    w = z.mul_low(v**3, g + 1)
    t = 1 + 0 * z
    rows = [[int(base[k])] for k in range(1, g + 1)]
    for i in range(1, g + 1):
        t = t.mul_low(w, g + 1)
        for k in range(i, g + 1):
            rows[k - 1].append(int(t[k]) * inv(i, p) % p)
    A = {p - 2 * k: N(row, p) * (factorial(2 * k) % p) for k, row in enumerate(rows, 1)}
    for j, f in A.items():
        s = (p - j) // 2
        assert f.degree() == s and int(f[s]) == factorial(2 * s) * inv(s, p) % p
    assert A[1] == 2 * T * N([0, 1], p) ** (g - T.degree())
    return T, A


def check_table(p, T, A):
    x = N([0, 1], p)
    v = x * (1 - x)
    num = (1 - v) ** 3
    den = v * v
    d = T.degree()
    ell = N([0] + [inv(k, p) for k in range(1, p)], p)
    assert ell == v * (1 - v) ** (p // 2 - 1 - 3 * d) * sum(
        int(T[i]) * num**i * den ** (d - i) for i in range(d + 1)
    )
    # Check all six substitutions for generic y by clearing denominators.
    for j in range(1, p - 1, 2):
        s = (p - j) // 2
        L = N([0] + [pow(k, -j, p) for k in range(1, p)], p)
        # v^p * L(y/(y-1)) / (1/(1-y))^p
        third = sum(pow(k, -j, p) * (-x) ** k * (1 - x) ** (p - k) for k in range(1, p))
        lhs = 2 * (x**p * L + (1 - x) ** p * L(1 - x) + v**p * third)
        # third = (1-y)^p L(y/(y-1))
        rhs = v ** (p - 2 * s) * sum(
            int(A[j][i]) * num**i * den ** (s - i) for i in range(s + 1)
        )
        assert lhs == rhs, (p, j, lhs, rhs)


def derivative_row(p, n, A, C):
    # C[i] = C(i-1,n-i-1). The normalized A_3 terms cancel.
    assert all((C[i] + C[n - i] - 1) % p == 0 for i in C)
    return sum(
        (
            entry(p, n, j)
            - (
                n * inv(n - j, p) * bern(p, p + j - n) * C[n - j]
                if 1 < j < n - 1
                else 0
            )
        )
        % p
        * f
        for j, f in A.items()
        if j > 1
    )


def check_rank(p):
    from derivative import constants, inputs, setup

    T, A = table(p)
    x = N([0, 1], p)
    d = T.degree()
    squarefree = T // T.gcd(T.derivative())
    k = squarefree.degree()
    rev = T.reverse(degree=d)
    trace = d - x * rev.derivative() * rev.inverse_series_trunc(d)
    basis = [A[p - 2 * s] for s in range(1, k + 1)]
    assert (
        M(
            [[int(((f - int(f[0])) % squarefree)[i]) for i in range(k)] for f in basis],
            p,
        ).rank()
        == k
    )
    _, syms, _, _ = setup(p, [])
    extra = inputs(p, extra=True)
    rows = []
    for n in range(8, p // 2 - 2, 2):
        c = constants(p, n, syms, extra)
        L = derivative_row(p, n, A, c)
        assert not L[0]
        rem = L % squarefree
        assert sum(int(trace[i]) * int(rem[i]) for i in range(k)) % p == 0
        rows.append([int(rem[i]) for i in range(k)])
    assert M(rows, p).rank() == k - 1
    print(
        "rank",
        p,
        d,
        k,
        len(rows),
        k - 1,
        "early deficit",
        k - 1 - M(rows[: k - 1], p).rank(),
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    total = 0
    for p in range(11, 170, 2):
        if fmpz(p).is_prime():
            total += verify(p)
            check_table(p, *table(p))
    print("even indices", total, flush=True)
    for p in (47, 71, 79, 127, 193, 229):
        check_rank(p)
