"""Check the nested matrices by evaluating at each allowed parameter."""

from flint import fmpz, fmpz_mod_poly_ctx, fq_default_ctx
from pathlib import Path
from math import comb
import sys
import subprocess


def compare(p, exe):
    ctx = fmpz_mod_poly_ctx(p)
    K = fq_default_ctx(modulus=ctx([1, -1, 1]), var="w")
    w = K.gen()
    g = p // 2
    H = g - 3
    data = subprocess.check_output([exe, str(p), "--columns"], text=True)
    data = [list(map(int, row.split())) for row in data.splitlines()]
    assert len(data) == 3 * (g + 2 * H)
    # Reconstruct each column function at the allowed roots of unity.
    # The three undetermined constants are immaterial by the geometric sum.
    cols = []
    for t in [-1, 0, 1]:

        def reconstruct(i, xi):
            v = data[3 * i + t + 1]
            f = [K(0) for _ in range(3)]
            for j in range(3, p + 1):
                f.append(f[j - 3] + xi ** ((1 + t - j) % 3) * v[j])
            return f

        cols.append(
            [reconstruct(i, xi) for xi in [-w, w - 1, K(1)] for i in range(g)]
            + [reconstruct(i, K(1)) for i in range(g, g + 2 * H)]
        )
    scales = [None] * (3 * g + 2 * H)
    for u in range(2, p):
        r = (pow(u, -1, p) - 1) % p
        Z = (K(u) - (1 - w)) / (K(u) - w)
        powers = [Z**i for i in range(p + 1)]
        assert powers[3] != 1 and powers[p] * Z == 1
        for t in [-1, 0, 1]:
            # Direct binomial moments, without using the rational recurrences.
            V = [K(0) for _ in scales]
            for a in range(1, p):
                b = r * a % p
                q = a + b
                if q >= p:
                    continue
                c = p - q
                v = K(comb(q, a) * pow(q, t, p) % p)
                if a <= g:
                    V[a - 1] = v
                if b <= g:
                    V[g + b - 1] = (-1) ** (p - b) * v
                if c <= g:
                    V[2 * g + c - 1] = (-1) ** (p - a) * v
                for flip, y in enumerate((w, 1 - w)):
                    x = v * y**a * (1 - y) ** b
                    m = K(u) - y**p
                    for s in range(H):
                        V[3 * g + 2 * s + flip] += x
                        x *= q * m
            factor = (Z - 1) * (1 - Z) ** t
            for i, (f, v) in enumerate(zip(cols[t + 1], V, strict=True)):
                calc = factor * sum(x * y for x, y in zip(f, powers, strict=True))
                if v != K(0) and scales[i] is None:
                    scales[i] = calc / v
                    assert scales[i] != K(0)
                assert calc == v * (scales[i] or K(1)), (p, u, t, i, v, calc)
    assert all(scales)
    return 3 * (p - 2) * len(scales)


def check(row):
    p, x, y, z, a, b, c, d = row
    g = p // 2
    assert p % 6 == 5 and fmpz(p).is_prime()
    assert x + y + z == 5 * g - 6
    assert a == c == g - 6 + (g - 6) // 2
    assert min(b, d) >= 0
    return p


def interval(lo, hi):
    return [p for p in range(lo, hi + 1) if p % 6 == 5 and fmpz(p).is_prime()]


def audit(table, hi):
    rows = [list(map(int, q.split())) for q in Path(table).read_text().splitlines()]
    assert [check(row) for row in rows] == interval(29, hi)
    print(len(rows), "primes,", sum(2 * (r[0] // 2 - 5) for r in rows), "prefix tests")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1] == "audit":
        audit(sys.argv[2], int(sys.argv[3]))
    elif sys.argv[1] == "compare":
        print(sum(compare(p, sys.argv[2]) for p in interval(29, 113)), "entries")
    else:
        exe = sys.argv[1]
        lo, hi = map(int, sys.argv[2:4])
        for p in interval(lo, hi):
            line = subprocess.check_output([exe, str(p)], text=True).strip()
            assert check(list(map(int, line.split()))) == p
            print(line, flush=True)
