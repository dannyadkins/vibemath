"""Polynomial moments for specialization blocks of the Fermat curve."""

from flint import nmod_poly as N, fmpq
from certificate import orbit_blocks, wild
from fourth import adjusted
from residue_test import digit_rows, weights
from flint import nmod_mat


def scalar(p, n):
    b = fmpq.bernoulli(p - n)
    return int(b.numerator) * pow(n * n * int(b.denominator), -1, p) % p


def series(p, m):
    assert 3 <= m <= p - 2
    zero = N([], p)
    one = zero + 1
    x = N([0, 1], p)
    ell = N([0] + [pow(j, -1, p) for j in range(1, p)], p)
    rows = [[], [ell]]
    for n in range(1, m):
        row = [zero] * (n + 1)
        for i, c in enumerate(rows[n]):
            t, r = divmod(c, x * (1 - x))
            assert not r
            row[i] -= (x * t).integral()
            row[i + 1] += t.integral()
        assert all(not f(0) and not f(1) and f.degree() < p for f in row)
        rows.append(row)
    # d=exp(sum b_j T^j). A_n=-B_{-n}(x,x^p).
    b = [zero] * (m + 1)
    for j in range(3, m + 1, 2):
        b[j] = scalar(p, j) * (x**j + (1 - x) ** j - 1)
    d = [one]
    A = [one]
    xp = x**p
    logA = [-ell if j == 1 else b[j](xp) for j in range(m + 1)]
    for n in range(1, m + 1):
        d.append(sum(k * b[k] * d[n - k] for k in range(1, n + 1)) * pow(n, -1, p))
        a = zero
        for f in reversed(rows[n]):
            a = a * xp - f
        assert n * a == sum(k * logA[k] * A[n - k] for k in range(1, n + 1))
        A.append(a)
    return rows, d


def projected(p, h, rows, d):
    x = N([0, 1], p)
    zero = N([], p)
    xp = (x**p) % h
    rev = h.reverse(degree=h.degree())
    trace = h.degree() - x * rev.derivative() * rev.inverse_series_trunc(h.degree())

    def tr(f):
        g = f % h
        return sum(int(trace[j]) * int(g[j]) for j in range(h.degree())) % p

    h0 = rows[3]
    answer = [zero]
    for n, row in enumerate(rows[1:], 1):
        a = [v % h for v in row]
        if n >= 3:
            multiple, r = divmod(d[n], d[3])
            assert not r
            for j, c in enumerate(multiple.coeffs()):
                for k, f in enumerate(h0):
                    a[j + k] = (a[j + k] - int(c) * f) % h
        for j in range(n - 1, 0, -1):
            a[j - 1] = (a[j - 1] + xp * a[j]) % h
        assert not a[0]
        R = N([tr(f) for f in a[1:]], p)
        assert R.degree() <= n - 2
        assert R(1 - x) == -R
        if n >= 2:
            assert R.reverse(degree=n - 2) == (-1) ** (n + 1) * R
        if n in (1, 2, 3, 4, 6):
            assert not R
        answer.append(R)
    return answer


def verify(p, m):
    rows, d = series(p, m)
    x = N([0, 1], p)
    hs = [x * x - x + 1] + [h for h, mult in orbit_blocks(p)]
    Rs = [projected(p, h, rows, d) for h in hs]
    Delta = (2 * x - 1) * (x + 1) * (x - 2)
    assert 54 * Rs[0][5] == -35 * scalar(p, 5) * Delta
    cnt = 0
    checked = 0
    for r in range(1, p - 1):
        if p > 83 and r > 7:
            break
        if not wild(p, r):
            continue
        u = pow(1 + r, -1, p)
        I = [i for i in range(1, p) if i + r * i % p < p]
        H = N([1], p)
        for i in I:
            H *= 1 - x * pow(i, -1, p)
        g = len(I)
        ok = adjusted(p, r)
        assert bool(ok) == bool(scalar(p, 5) and Delta(u))
        if ok:
            coords, old = digit_rows(p, r, hs[1:])
            checked += 1
        else:
            V = nmod_mat([[pow(i, k, p) for k in range(-1, g - 1)] for i in I], p)
            terms = nmod_mat([weights(p, r, h) for h in hs], p)
            forms = nmod_mat(
                [
                    (
                        (x - 1) ** (i - 1)
                        * (x + pow(r, -1, p)) ** (r * i % p - 1)
                        * x ** (p - i - r * i % p - 1)
                    ).coeffs()
                    for i in I
                ],
                p,
            )
            coords = (V.inv() * forms * terms.transpose()).tolist()
        nr = min(g, m + 1)
        for j, (h, R, column) in enumerate(zip(hs, Rs, zip(*coords))):
            A = N(list(map(int, column)), p).mul_low(H.inverse_series_trunc(g), g)
            W = [
                -int(A[n]) * pow(u, n - 1, p) * pow(1 - u, -1, p) % p for n in range(nr)
            ]
            for n in range(1, nr):
                c = 0 if n < 3 else int(d[n](u)) * pow(int(d[3](u)), -1, p)
                assert R[n](u) == (W[n] - c * W[3]) % p
            if not j:
                assert (W[3] * (1 - u + u * u) + scalar(p, 3) * int(Delta(u))) % p == 0
            if not ok:
                continue
            assert Rs[0][5](u)
            lam = int(Rs[0][8](u)) * pow(int(Rs[0][5](u)), -1, p) % p
            assert (
                -(1 - u) * pow(u, -7, p) * (int(R[8](u)) - lam * int(R[5](u)))
            ) % p == ([0] + old)[j]
        cnt += 1
    assert cnt
    print(
        p,
        "series through",
        m,
        "orbits",
        len(hs),
        "primitives",
        cnt,
        "sixth rows",
        checked,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in [31, 37, 41, 47, 59, 61, 71, 83, 97, 107, 127, 149, 193, 311]:
        verify(p, min(p - 2, 40))
