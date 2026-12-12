"""Exact rational checks of the reflection formulas for general cubics."""

from flint import ctx, fmpq as Q, fmpq_series as S

ORDER = 26
ctx.cap = 2 * ORDER + 14
X = S([0, 1])
ONE = S([1])


def zero(f, precision):
    assert f.prec >= precision
    for i in range(precision):
        assert not f[i], (i, f[i])
    return precision


def column(e, H, size):
    # K_e after removing the formal power and L_e, from (247).
    factor = Q(1)
    v = []
    L = H.log()
    for i in range(size):
        if i:
            factor *= 2 * (e - i + 1) / (2 * e - i + 1)
        v.append(factor * ((e - i) * L).exp()[i])
    return S(v)


def coefficients(P, kmax):
    # Taylor in z-t, coefficients are series in t. No saddle change here.
    def taylor(f, count):
        v = [f]
        for i in range(1, count):
            v.append(v[-1].derivative() / i)
        return v

    p = taylor(P, 4)
    v = taylor(P.inv().integral(), 2 * kmax + 1)
    c = [None]
    for k in range(1, kmax + 1):
        v = [
            sum(p[j] * (i - j + 1) * v[i - j + 2] for j in range(min(i, 3) + 1))
            for i in range(len(v) - 2)
        ]
        c.append((-1) ** (k + 1) * v[0])
    return c


def reflected(l, b):
    N = ORDER
    K = N // 2 + 1
    P = ONE
    for u in l:
        P *= 1 - u * X
    V = P.inv().integral()
    G = V.reversion().integral()
    H = 2 * G / (X * X)
    q = X * (2 * V.integral() / (X * X)).sqrt()
    sigma = q.reversion()(-q)
    count = zero(sigma(sigma) - X, N)
    c = coefficients(P, K + 1)
    L = [Q(1)]
    for i in range(K):
        L.append(L[-1] / (2 * (b - i) - 1))
    terms = [L[i] * X ** (2 * i) * column(b - i, H, N - 2 * i) for i in range(K)]
    F = [
        sum(((-2) ** m) * (m + 1) * terms[m + j] for m in range(K - j))
        for j in range(K)
    ]
    for j in range(1, K):
        rhs = -V * F[j - 1] + sum(c[k] * F[j - 1 + k] for k in range(1, K - j + 1))
        count += zero(X * F[j].derivative() - (2 * b + 1) * F[j] - X * rhs, N)
    # Compute E from the c's by the exponential recurrence in Z.
    E = [ONE]
    for n in range(1, K):

        def integral(k):
            f = c[k + 1].integral()
            return f(sigma) - f

        E.append(sum(k * integral(k) * E[n - k] for k in range(1, n + 1)) / n)
    left = F[1](sigma) * sum(E[i] * F[i] for i in range(K))
    right = F[0](sigma) * sum(E[i] * F[i + 1] for i in range(K - 1))
    count += zero(left - right, N)
    return count


def pole(x, y, m):
    a = -x * (1 - x) / (x - y) ** 2
    u = (m * x - X * y) / (m - X)
    V = a * m * (y * (u / x).log() + (1 - y) * ((1 - u) / (1 - x)).log())
    P = (1 - X / m) * (1 - y * X / (x * m)) * (1 - (1 - y) * X / ((1 - x) * m))
    count = zero(P * V.derivative() - 1, ORDER)
    H = 2 * V.reversion().integral() / (X * X)
    # Work independently in X=u-x. The other series use t=m*(u-x)/(u-y).
    T = m * X / (x - y + X)
    # B_e evaluated by the original operator in the center, with u fixed.
    # Coefficients of delta^k as X^(-k-2e-1) times regular series.
    limit = 10
    C = [x - y + X] * limit
    C[0] = ONE * (x - y)
    L = Q(1)
    for e in range(limit):
        rhs = (m * (x - y) / (x - y + X)) * (-a * m * m * (x - y) / (x - y + X)) ** e
        rhs *= L * ((x - y + X) / m) ** (2 * e + 1) * column(Q(e), H, e + 1)(T)
        count += zero(C[0] - rhs, e + 1)
        A = [ONE * x * (1 - x), (1 - 2 * x) * X, -X * X]
        # Apply (x+delta)(1-x-delta)/(X-delta) times d/d(delta).
        B = []
        for k in range(len(C) - 1):
            d = sum(A[j] * (k - j + 1) * C[k - j + 1] for j in range(min(k, 2) + 1))
            B.append(d + (B[-1] if B else 0))
        C = B
        L *= 2 * e + 1
    return count


if __name__ == "__main__":
    cases = [
        (0, 0, 0),
        (1, 1, 1),
        (1, -1, 0),
        (1, 2, -3),
        (2, 3, 7),
        (Q(1, 3), Q(5, 7), Q(-3, 2)),
    ]
    total = sum(reflected(l, b) for l in cases for b in (Q(1, 4), Q(-13, 8), Q(7, 12)))
    print("reflection and derivative coefficients", total)
    total = sum(
        pole(Q(x), Q(y), Q(m))
        for x in (2, 3, -2, 5)
        for y in (-3, 4, 6)
        for m in (1, -2, Q(7, 5))
    )
    print("graph and pole coefficients", total)
