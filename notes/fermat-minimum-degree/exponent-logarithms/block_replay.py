"""Independent calculation by power sums on each lifted block in the line coordinate."""

from flint import nmod_poly as N, fmpz
from math import comb
from block_test import check, lean
from pathlib import Path


def power(p, i):
    # p B_{p-i} modulo p^2
    v = sum(pow(a, p - i, p * p) for a in range(1, p))
    assert v % p == 0
    return v // p * pow(-i, -1, p) % p


def direct(h, p, w, b, ell):
    """R_5(0), R_7(0), R'_8(0), R'_10(0) without the Bernoulli matrix."""
    x = N([0, 1], p)
    d = h.degree()
    assert h.reverse() == h
    assert not ell % h
    y = 1 - x.pow_mod(p, h)
    g, W, _ = y.xgcd(h)
    assert g == 1
    tr = (d - x * h.derivative() * h.inverse_series_trunc(p + d)).truncate(p + d)

    def traces(f):
        return (tr * f.reverse(degree=d)).right_shift(d).truncate(p)

    S = traces(W)
    D = traces(W * W % h)
    L = list(map(int, S.coeffs()))
    L.extend([0] * (p - len(L)))
    assert all((L[i] + L[p - i]) % p == 0 for i in range(1, p))

    def A(j):
        return sum(L[k] * pow(w[k], j, p) for k in range(1, p)) % p

    a = A(3)
    assert A(1) == 0

    def R(j):
        return (a * b[j] * pow(b[3], -1, p) - A(j)) % p

    harmonics = [0]
    for k in range(1, p):
        harmonics.append((harmonics[-1] + w[k]) % p)

    def derivative(n):
        c = sum(b[j] * b[n - j] for j in range(3, n - 2, 2)) * pow(2 * b[3], -1, p) % p
        J = (ell * N([pow(t, n - 1, p) for t in w], p)).truncate(p)
        return (
            c * a
            + sum(
                int(J[k]) * L[k]
                - pow(w[k], n - 1, p) * (L[k] * harmonics[k - 1] + int(D[k]) * w[k])
                for k in range(1, p)
            )
        ) % p

    return R(5), R(7), derivative(8), derivative(10)


def replay(p):
    g = p // 2
    d = (g - 1) // 3
    t = N([0, 1], p)
    v = t * (1 - t)
    Q = 1 - v
    T = N(
        [comb(g - i - 1, 2 * i) * pow(2 * i + 1, -1, p) % p for i in range(d, -1, -1)],
        p,
    )
    w = [0] + [pow(i, -1, p) for i in range(1, p)]
    ell = N(w, p)
    b = {j: power(p, j) for j in (3, 5, 7)}
    a, c, u, s = direct(Q, p, w, b, ell)

    def ratio(x, y):
        return x * pow(y, -1, p) % p

    k = ratio(u, a)
    m = b[5] * w[2] % p
    l = ratio(s - m * a, c)
    V = []
    rem = ell // (v * Q**2)
    assert rem * v * Q**2 == ell
    for f, r in T.factor()[1]:
        n = f.degree()
        assert f(27 * w[4] % p) != 0
        assert t.pow_mod(p**n, f) == t % f
        for q, _ in fmpz(n).factor():
            assert (t.pow_mod(p ** (n // int(q)), f) - t).gcd(f) == 1
        # Compose the homogeneous polynomial by Horner's rule.
        H = 0 * t + 1
        B = 0 * t + 1
        for i in reversed(range(n)):
            B *= v**2
            H = H * (Q**3) + int(f[i]) * B
        assert H.derivative().gcd(H) == 1
        rem, z = divmod(rem, H**r)
        assert not z
        a, c, u, s = direct(H, p, w, b, ell)
        V.append((n * 6, r, 8 * (u - k * a) % p, 10 * (s - l * c - m * a) % p))
    assert rem == 1
    return sorted(V), [ratio(k, b[3]), ratio(l, b[3])]


if __name__ == "__main__":
    import re

    content = Path(__file__).with_name("NinthCertificates.lean").read_text()
    for q in re.findall(r"theorem large_(\d+)", content):
        p = int(q)
        V, K = replay(p)
        r, n, _ = check(p, V)
        assert r and lean(p, V, r) in content
        print(p, len(V), r, n, *K, flush=True)
