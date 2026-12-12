"""Minors of the first symbol matrices in the line filtration."""

from flint import fmpz
from cauchy import series, symbol_rows
from cup import input_line
import subprocess
import sys
from collections import Counter


def coefficients(p, inv, B, proc):
    beta = {i: B[p - i] * inv[p - i] % p for i in range(3, 14, 2)}
    C = {}
    for n in [8, 10, 12, 14]:
        proc.stdin.write(input_line(p, n, B))
        proc.stdin.flush()
        q, m, *v = map(int, proc.stdout.readline().split())
        assert q == p and n == m and len(v) == (n - 4) // 4
        for i, x in zip(range(2, (n - 2) // 2, 2), v, strict=True):
            t = n - i - 1
            C[t - 1, i] = (x * pow(beta[i + 1] * beta[t], -1, p) + t) * inv[n] % p
            C[i, t - 1] = (1 - C[t - 1, i]) % p
    if p >= 47:
        _, (k, l) = symbol_rows(p, inv, B)
        assert (k, l) == (C[2, 4], C[2, 6])
    return beta, C


def minors(p, inv, beta, C):
    a = beta[5] * C[4, 2] % p
    b = beta[3] * C[2, 4] % p
    c = beta[7] * C[6, 2] % p
    d = beta[5] * inv[2] % p
    e = beta[3] * C[2, 6] % p
    f = beta[9] * C[8, 2] % p
    g = (f * inv[3] + pow(beta[3], 3, p) * (inv[24] - inv[6] * C[2, 8])) % p
    h = beta[7] * C[6, 4] % p
    i = beta[5] * C[4, 6] % p
    return (
        (a * d - b * c) % p,
        ((a * d - b * c) * i + e * (b * f - a * h)) % p,
        b * e * g % p,
    )


def run(exe, limit):
    count = Counter()
    with subprocess.Popen(
        [exe, "--solve"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as proc:
        for p in range(41, limit, 2):
            if not fmpz(p).is_prime():
                continue
            _, inv, B = series(p)
            if 0 in B[2::2]:
                continue
            beta, C = coefficients(p, inv, B, proc)
            vals = minors(p, inv, beta, C)
            count["regular"] += 1
            small, degenerate = seventh(p, inv, beta, C)
            if not vals[0]:
                print("fifth minor failed", p)
            if vals[1] * vals[2] == 0:
                print("sixth minor degenerates", p, vals)
            if degenerate:
                print("seventh minor degenerates", p)
            if small or degenerate:
                count["direct"] += 1
                count["small"] += int(small)
            else:
                count["separated"] += 1
        proc.stdin.close()
        assert proc.wait() == 0
    print("total", count)


def bforms(p, inv, beta):
    from flint import nmod_poly as Poly

    x = Poly([0, 1], p)
    b = {
        i: (1 - x**i - (1 - x) ** i) * (beta[i] * inv[i] % p) for i in (3, 5, 7, 9, 11)
    }
    d = [x**0]
    for n in range(1, 15):
        d.append(sum((i * b[i] * d[n - i] for i in b if i <= n), 0 * x) * inv[n])
    return x, b, d


def control(p, inv, d, u):
    J = u * (1 - u) % p
    tr = (2, 1, -1, -2, -1, 1)
    fac = [1]
    r = [0] * 15
    for q in range(1, p):
        fac.append(fac[-1] * q % p)
        a = u * q % p
        if a >= q:
            continue
        j = 2 * a - q
        v = (
            fac[q]
            * pow(fac[a] * fac[q - a], -1, p)
            * (u * tr[j % 6] - tr[(j - p) % 6])
            % p
        )
        for n in range(1, 15):
            v = v * inv[q] % p
            r[n] += v
    for n in range(1, 15):
        r[n] = r[n] * inv[(1 - J) % p] % p
    t = r[3] * inv[int(d[3](u))] % p
    for n in range(1, 15):
        r[n] = (r[n] - t * int(d[n](u))) % p
    assert not any(r[1:5]) and not r[6] and r[5]
    return r


def higher(p, inv, beta, C):
    x, b, d = bforms(p, inv, beta)
    J = x * (1 - x)
    S = 1 - J
    for i in (2, 4, 6):
        C[i, i] = inv[2]
    rows = {}
    for n in (6, 8, 10, 12, 14):
        H = {i: b[n - i] * C[n - i - 1, i - 1] for i in range(5, n - 1, 2)}
        if n == 14:
            rho = None
            seen = 0
            for u in range(3, p):
                if (u * u - u + 1) % p == 0 or u in (p - 1, (p + 1) // 2):
                    continue
                if (pow(u, p, p * p) + pow(1 - u, p, p * p) - 1) % (p * p) == 0:
                    continue
                R = control(p, inv, d, u)
                for m, T in rows.items():
                    assert (R[m] - sum(int(v(u)) * R[i] for i, v in T.items())) % p == 0
                r = (
                    (R[n] - sum(int(v(u)) * R[i] for i, v in H.items()))
                    * pow(R[5] * pow(int(b[3](u)), 3, p), -1, p)
                    % p
                )
                if rho is None:
                    rho = r
                assert rho == r
                seen += 1
                if seen == 2:
                    break
            assert seen == 2
            H[5] += rho * b[3] ** 3
        H[3], rem = divmod(d[n] - sum((v * d[i] for i, v in H.items()), x * 0), d[3])
        assert not rem
        diff = H[3] - b[n - 3] * C[n - 4, 2]
        assert not diff % (J**3)
        for v in H.values():
            assert not v % J
        rows[n] = H
    return x, J, S, rows


def determinant(x, J, rows, ns):
    from itertools import permutations

    m = len(ns)
    ans = x * 0
    for perm in permutations(range(m)):
        neg = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])
        t = x**0 * (-1) ** neg
        for n, j in zip(ns, perm, strict=True):
            t *= rows[n].get(3 + j * 2, 0 * x) // J
        ans += t
    return ans


def seventh(p, inv, beta, C):
    x, J, S, rows = higher(p, inv, beta, C)
    delta, a, b = minors(p, inv, beta, C)
    assert determinant(x, J, rows, [8, 10]) == S**2 * delta
    assert determinant(x, J, rows, [8, 10, 12]) == a * S**3 + b * J**2
    d = determinant(x, J, rows, [10, 12, 14])
    t = int(d(0))
    h = d - t * S**6
    u = int((h // (J**2))(0))
    y = h - u * S**3 * J**2
    v = int((y // (J**4))(0))
    assert d == t * S**6 + u * S**3 * J**2 + v * J**4
    # t, v nonzero exclude zeros at the cusps and at S=0.
    degenerate = (t * v * (u * u - 4 * t * v)) % p == 0
    small = p - 1 < 3 * 9 + 12 * 17
    if degenerate or small:
        assert fallback(p, inv, x, J, rows) == 45, p
    return small, degenerate


def fallback(p, inv, x, J, rows):
    from flint import nmod_mat as M, nmod_poly as Poly

    D = p - 3

    # Restore both homogeneous variables, then set Y=1.
    def homogeneous(h, d):
        return sum((int(h[i]) * x**i * (1 + x) ** (d - i) for i in range(d + 1)), 0 * x)

    Q = homogeneous(J * determinant(x, J, rows, [10, 12, 14]), 15)
    assert Q and Q.degree() <= 15
    q = [int(Q[i]) for i in range(16)]
    H = {
        n - 1: {
            i - 1: [int(c) for c in homogeneous(w, n - i)]
            for i, w in row.items()
            if i <= 7
        }
        for n, row in rows.items()
    }
    invfac = [1]
    for i in range(1, p):
        invfac.append(invfac[-1] * inv[i] % p)
    log = Poly([(-1) ** k * inv[k + 1] for k in range(9)], p)
    f = Poly([(-1) ** k for k in range(9)], p)
    L = []
    for i in range(D + 1):
        L.append([int(f[k]) * invfac[i] % p for k in range(9)])
        f = f.mul_low(log, 9)

    def op(A, h, d):
        R = [0] * (D - d + 1)
        for i, w in h.items():
            if i in A:
                for l, c in enumerate(w):
                    if c:
                        for k in range(len(R)):
                            R[k] += c * A[i][k + l]
        return [r % p for r in R]

    cols = []
    for j in [2, 4, 6]:
        m = Q.degree()
        t0 = D - j
        for a in range(15):
            g = [0] * (t0 + 1)
            if a < m:
                g[a] = 1
                for k in range(t0 - 15 + 1):
                    g[m + k] = (
                        -sum(c * g[k + i] for i, c in enumerate(q[:m])) * inv[q[m]] % p
                    )
            else:
                g[t0 - 15 + 1 + a] = 1
            A = {j: g}
            assert not any(op(A, {j: q}, j + 15))
            for r in (5, 7):
                A[r] = op(A, H[r], r)
            vtop = [0] * (D + 2)
            for i, w in A.items():
                for k, c in enumerate(w):
                    for l in range(i + 2):
                        vtop[k + l] += c * L[k][l] * L[D - i - k][i + 1 - l]
            column = [v % p for v in vtop]
            for r in [9, 11, 13]:
                column.extend(op(A, H[r], r))
            cols.append(column)
    matrix = M(cols, p)
    assert matrix.nrows() == 45
    return matrix.rank()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(sys.argv[1], int(sys.argv[2]))
