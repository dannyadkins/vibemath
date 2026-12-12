"""Integral minors for the nonsplit sixth-root pair near half the exponent."""

from math import comb, gcd, lcm
from flint import fmpq as Q, fmpq_poly as R, fmpz_mat as M, fmpq_series, ctx
from functools import cache


@cache
def graph(n):
    # z(t)=t*sum_i c_i t^(3i), 3z'=1-z^3.
    z = [Q(1, 3)]
    zz = []
    for k in range(n):
        zz.append(sum(z[j] * z[k - j] for j in range(k + 1)))
        z.append(-sum(zz[j] * z[k - j] for j in range(k + 1)) / (3 * (3 * k + 4)))
    return R([6 * z[i] / (3 * i + 2) for i in range(n + 1)])


def columns(B, m, n, extra_factor=R([1])):
    H = graph(n)
    old = ctx.cap
    ctx.cap = n + 1
    try:
        S = fmpq_series(H)
        h = S.inv() ** 3
        assert h.prec == n + 1
        h = R([h[i] for i in range(n + 1)])
        t = (S.log() * Q(B, 4)).exp()
        assert S.prec == t.prec == n + 1
        g = R([t[i] for i in range(n + 1)])
    finally:
        ctx.cap = old
    D, N = [1], [1]
    for j in range(3 * n):
        D.append(D[-1] * (B - 2 * j))
        N.append(N[-1] * (B - 4 * j))
    rows = [[Q(0)] * (n + 1) for j in range(n // 2 + 1)]
    for r in range(n + 1):
        for j in range(min(r, n - r) + 1):
            i = r - j
            k = r + j
            rows[j][k] = g[i] * Q(27**i * N[3 * r] * D[6 * j], D[3 * k] * N[3 * j])
        g = g.mul_low(h, n + 1) if n > r else None
    mult = R([(-1) ** j * comb(m, j) for j in range(m + 1)]) * extra_factor
    return [R(row).mul_low(mult, n + 1) for row in rows]


def certify(C, lam, extra=2, bound=None):
    K = C - (1 + lam) // 2
    if bound is not None:
        K = min(K, bound)
    m = max(1, K - 2)
    a = m + (lam - 13) // 3
    return minor(lam, m, a, extra)


def minor(lam, m, a, extra=2, extra_factor=R([1])):
    if a < 0:
        return 0, 1
    n = 2 * a + 1 + 2 * extra
    B = lam - 16
    V = columns(B, m, n, extra_factor)
    rows = []
    for k in range(a + 1, n + 1):
        r = [c[k] for c in V]
        l = lcm(*(int(x.q) for x in r))
        vals = [int(x * l) for x in r]
        rows.append(vals)
    assert len(rows) == len(V) + extra
    d = 0
    for j in range(extra + 1):
        mat = M(rows[j : j + len(V)])
        d = gcd(d, int(mat.det()))
    return n, strip(d)


@cache
def small_factors():
    from math import factorial

    return factorial(10000)


def strip(d):
    if d:
        g = gcd(d, small_factors())
        while g > 1:
            d //= g
            g = gcd(d, g * g)
    return d


def test(C, bound=None):
    large = 0
    count = 0
    for lam in range(21 - 2 * C if bound is None else -131, 2 * C, 2):
        n, d = certify(C, lam, bound=bound)
        count += 1
        large = max(large, n)
        assert d == 1, (C, lam, n, d)
    print("verified", C, bound, count, large, flush=True)


def triple():
    # A <= 4, so 2 copies of each cusp suffice.
    for r in (1, 2, 3):
        for lam in range(1, 14, 2):
            q = 6 + 3 * r + lam - 13
            if 0 <= q <= 9:
                n, d = minor(lam, 2, q // 3, 3, R([1, 1]) ** r)
                assert d == 1 and n <= 13, (r, lam, q, d)


def six():
    for r in (1, 3, 5, 7):
        for q, l in [(1, 0), (3, -1), (3, 1)]:
            lam = q + 10 - 6 * r
            B = lam - 16
            b = Q(B, 4)
            c = (-(b - 2) * (b - 3) / (5 * (2 * b - 1)) - 1 - l) / r
            n = 9
            V = columns(B, 1, n, R([1, -c, 1]) ** r)
            delta = R([1, l]) - V[0]
            assert delta[0] == delta[1] == 0
            d = 0
            for j in range(1, n // 2 + 1):
                delta -= V[j] * delta[2 * j]
                d = gcd(d, int(delta[2 * j + 1].p))
            assert strip(d) == 1, (r, q, l, lam, d)


def compare():
    # Work directly with G(V) and the unreduced factorials of (71).
    from obstruction import graph as field_graph

    count = 0
    for lam in (-139, -131, -11, 1, 5, 7, 55, 159):
        p = next(p for p in (10007, 10037) if (p + lam) % 4 == 0)
        b = (p + lam - 16) // 4
        n = 197 if lam == -139 else 35
        H = field_graph(p, 2 * b + 1)
        factorial = [1]
        for i in range(1, 2 * b + 1):
            factorial.append(factorial[-1] * i % p)
        V = columns(lam - 16, 0, n)
        powers = {}
        for j, col in enumerate(V):
            e = b - 3 * j
            first = factorial[2 * e] * pow(factorial[e] * pow(6, e, p), -1, p) % p
            for i in range(0, n - 2 * j + 1):
                k = e - 3 * i
                if k not in powers:
                    powers[k] = H.pow_trunc(k, 2 * b + 1)
                a = (
                    factorial[e + k]
                    * int(powers[k][e + k])
                    * pow(factorial[k] * first, -1, p)
                    % p
                )
                r = col[2 * j + i]
                assert a == int(r.p) * pow(int(r.q), -1, p) % p, (
                    p,
                    lam,
                    b,
                    j,
                    i,
                    k,
                    a,
                    r,
                    int(r.p) * pow(int(r.q), -1, p) % p,
                )
                count += 1
    print("direct coefficients", count, flush=True)


if __name__ == "__main__":
    import sys

    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    compare()
    triple()
    six()
    print("triple and six verified")
    test(28, 70)
    if len(sys.argv) > 1:
        test(int(sys.argv[1]))
