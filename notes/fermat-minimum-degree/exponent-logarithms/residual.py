"""Integer columns for the nonsplit standard-disk test."""

from flint import fmpz, fmpz_poly as Poly, fmpz_mat as ZM
from math import factorial
import subprocess
from random import Random
import sys


def kernels(h):
    z = Poly([0, 1])
    b = 1 + 3 * z + 3 * z * z
    F = [Poly([1])]
    for e in range(h + 1):
        yield Poly([a[0] for a in reversed(F)])
        G = [Poly([]) for _ in range(e + 2)]
        for k, u in enumerate(F):
            G[k] += b * u.derivative()
            G[k + 1] += (e + 1 + k) * b * u
        F = G


def make(L):
    z = Poly([0, 1])
    T = [None] + list(kernels(L // 2 + 1))
    X, Y = [], []
    for a in range(1, L + 1):
        D = 1 - z
        for j in range(a):
            D *= a - j * z
        X.append([(D * a ** (1 + t), a - 1 + t, 2 * z - 1) for t in (-1, 0, 1)])
    for s in range(L // 2):
        v = (1 + z) ** s * (1 + 3 * z + 3 * z * z)
        Y.append(
            [
                (v * T[e + 1] * (-1) ** e * 3 ** (s + 1 - e), 2 * e, 2 * z + 1)
                if e >= 0
                else (0 * z, 0, z)
                for e in [s - 1, s, s + 1]
            ]
        )
    out = []
    for col in X + Y:
        vals = []
        for f, m, r in col:
            row = []
            for i in range(L + 4):
                row.append(f[m] if m >= 0 else fmpz(0))
                f = f * r
            vals.append(row)
        out.append([v for trip in zip(*vals) for v in trip])
    return out[:L], [[a * (-3) ** (i // 6) for i, a in enumerate(v)] for v in out[L:]]


def matrix(X, Y, eps, seed):
    cols = []
    for i, x in enumerate(X, 1):
        cols.append(x)
        if i % 2 == 0:
            cols.append(Y[i // 2 - 1])
    n = len(cols)
    rng = Random(seed)
    samples = [[rng.randrange(1, 32) for _ in range(6)] for _ in range(n)]
    rows = []
    for v in cols:
        vec = [x for i, x in enumerate(v) if (i // 3) % 2 == eps]
        assert len(vec) >= n + 5
        rows.append(
            [
                sum(vec[j + k] * s for k, s in enumerate(r))
                for j, r in enumerate(samples)
            ]
        )
    return rows


def scan(L, exe, ep):
    X, Y = make(L)
    n = L + L // 2
    left = [fmpz(0)] * (L + 1)
    for seed in range(10):
        rows = matrix(X, Y, ep, seed)
        data = str(n) + "\n" + "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
        r = subprocess.run([exe], input=data, text=True, stdout=subprocess.PIPE)
        if r.returncode == 2:
            continue
        r.check_returncode()
        det = [fmpz(int(d, 16)) for d in r.stdout.splitlines()]
        assert len(det) == n
        for j in [1, 3, 11, 24]:
            if j <= n:
                assert det[j - 1] == ZM([v[:j] for v in rows[:j]]).det()
        for i in range(1, L + 1):
            t = left[i].gcd(abs(det[i + i // 2 - 1]))
            b = fmpz(factorial(i + 6))
            while (d := t.gcd(b)) > 1:
                t //= d
            left[i] = t
        bad = [i for i in range(1, L + 1) if left[i] != 1]
        print(
            L,
            ep,
            seed,
            det[-1].bit_length(),
            len(bad),
            [(i, left[i].bit_length()) for i in bad[:4]],
            flush=True,
        )
        if not bad:
            return
    print([(i, left[i]) for i in bad])
    raise ValueError


def replay(p):
    from flint import fq_default_ctx, fmpz_mod_poly_ctx
    from math import comb

    K = fq_default_ctx(modulus=fmpz_mod_poly_ctx(p)([1, -1, 1]), var="w")
    w = K.gen()
    delta = 2 * w - 1
    L = p - 7
    X, Y = make(L)
    A = [[0 for _ in x] for x in X]
    B = [[K(0) for _ in y] for y in Y]
    for u in range(2, p):
        r = (pow(u, -1, p) - 1) % p
        weights = [u * (1 - u) * pow(2 * u - 1, i, p) % p for i in range(L + 4)]
        for a in range(1, p):
            b = r * a % p
            q = a + b
            if q >= p:
                continue
            k = comb(q, a) % p
            for j in range(3):
                if a <= L:
                    c = k * pow(q, j - 1, p) % p
                    for i, v in enumerate(weights):
                        A[a - 1][3 * i + j] += c * v
        for j in range(3):
            m = [K(0) for _ in Y]
            for a in range(1, p):
                b = r * a % p
                q = a + b
                if q >= p:
                    continue
                v = w**a * (1 - w) ** b * (comb(q, a) * pow(q, j - 1, p) % p)
                for s in range(len(Y)):
                    m[s] += v
                    v *= q * (u - (1 - w))
            for s, y in enumerate(m):
                for i, x in enumerate(weights):
                    B[s][3 * i + j] += x * y
    for a, row in enumerate(X, 1):
        assert all(
            (v + factorial(a) * a * x) % p == 0
            for v, x in zip(row, A[a - 1], strict=True)
        )
    for s, row in enumerate(Y):
        for i, (v, x) in enumerate(zip(row, B[s], strict=True)):
            assert 3 ** (s + 1) * x == -int(v % p) * delta ** (s + (i // 3) % 2), (
                p,
                s,
                i,
                v,
                x,
            )
    return 3 * (L + 4) * (L + L // 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1] == "compare":
        count = sum(replay(p) for p in [11, 17, 23, 29, 41, 47, 53, 59])
        assert count == 41976
        print(count, "entries")
    else:
        L = int(sys.argv[2])
        assert 1 <= L <= 170
        for parity in range(2):
            scan(L, sys.argv[1], parity)
