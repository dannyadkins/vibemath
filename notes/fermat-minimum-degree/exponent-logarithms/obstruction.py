"""Check extreme coefficients at the two nonsplit sixth-root poles."""

from flint import fmpz
from flint import nmod_poly as N


def graph(p, k):
    x = N([0, 1], p)
    z = x * pow(3, -1, p)
    n = 2
    while n < k:
        n = min(2 * n, k)
        t = 1 - (z**3).truncate(n)
        F = z.derivative().mul_low(t.inverse_series_trunc(n - 1), n - 1).integral()
        z += t.mul_low(x * pow(3, -1, p) - F, n)
    assert (1 - z**3 - 3 * z.derivative()).truncate(k - 1) == 0
    return z.truncate(k - 1).integral()


def tests(p):
    h = (p - 7) // 2
    if h <= 4:
        return [], [0] * 3
    G = graph(p, h + 6)
    V = [None, G, G**2, G**3]
    zeros = []
    c = [0, 0, 0]
    for s in range(4, h):

        def offset(t, s=s):
            k = (s + t - 1) % 3 + 1
            return k + 2 * t, bool(V[k][s + t + k])

        r = [offset(t) for t in [-3, -1, 0, 1]]
        top = max(i for i, _ in r)
        vals = [v for i, v in r if i < top]
        for j in range(len(vals)):
            if not any(vals[: j + 1]):
                c[j] += 1
        if not any(vals):
            zeros.append((p, s, r))
    return zeros, c


def compare(p):
    from math import comb, factorial

    x = N([0, 1], p)
    f = x * x - x + 1
    g = (p - 1) // 2
    G = graph(p, p - 1)
    powers = [x**0]
    for _ in range(g):
        powers.append(powers[-1].mul_low(G, p))
    phi = [
        N(
            [
                factorial(e) * comb(e + k, k) * int(powers[k][e + k]) % p
                for k in range(e + 1)
            ],
            p,
        )
        for e in range(g)
    ]
    w = x
    y = 1 - w
    for u in range(2, p):
        Z = (u - y) * (u - w).pow_mod(p * p - 2, f) % f
        assert Z.pow_mod(p + 1, f) == 1 and Z.pow_mod(3, f) != 1
        pairs = []
        for a in range(1, p):
            q = a * pow(u, -1, p) % p
            if q > a:
                pairs.append(
                    (q, (comb(q, a) % p) * w.pow_mod(a, f) * y.pow_mod(q - a, f) % f)
                )
        for e in range(g):
            direct = sum(pow(q, e, p) * v for q, v in pairs) % f
            assert (
                direct == (Z - 1) * (1 - Z).pow_mod(e, f) * phi[e].compose_mod(Z, f) % f
            ), (u, e)
    print("comparison", p, g * (p - 2), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (11, 17, 23, 29, 41, 53, 83, 101, 113):
        compare(p)
    counts = [0] * 3
    total = 0
    cases = 0
    for p in range(11, 15001, 6):
        if not fmpz(p).is_prime():
            continue
        z, c = tests(p)
        total += 1
        cases += max(0, (p - 7) // 2 - 4)
        assert not z, (p, z)
        counts = [i + j for i, j in zip(counts, c, strict=True)]
    print("tested", total, cases, counts)
