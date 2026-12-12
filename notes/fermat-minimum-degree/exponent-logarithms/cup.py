"""Irregular cup-product tests. Run with assertions enabled and python-flint."""

import math
import subprocess
import sys

from flint import fmpz, nmod_mat as M
from cauchy import series
from weighted import factorials


def jobs(maximum):
    for p in range(11, maximum + 1, 2):
        if not fmpz(p).is_prime():
            continue
        _, inv, B = series(p)
        for n in range(8, p - 1, 2):
            if not B[n]:
                yield p, n, inv, B


def input_line(p, n, B):
    return " ".join(map(str, [p, n, *B[: p + 2 - n : 2]])) + "\n"


def reference(p, n, inv, B, exe):
    from period_regulator import rows

    data = subprocess.check_output(
        [exe, "--matrix"], input=input_line(p, n, B), text=True
    )
    *W, last = [list(map(int, r.split())) for r in data.splitlines()]
    _, I = factorials(p, inv)
    D = [-2 * B[i] * I[i] % p for i in range(0, p - 1, 2)]
    d = n - 2
    m = p - 1 - d
    k = (d - 2) // 4
    g = p // 2
    j = m // 2
    t = g + j
    assert len(W) == 2 * k
    for q in (1, 2):
        for l, row in enumerate(rows(p, n, D, q)):
            z = 2 * l + 2
            scale = math.comb(d, z) * pow(q, d, p) % p
            out = [
                a * scale * pow(math.comb(d, i), -1, p) % p
                for i, a in zip(range(2, d // 2, 2), row[:-1], strict=True)
            ]
            out.append(-row[-1] * scale * inv[g] * 2 * j * t * inv[4] * I[d] % p)
            assert out == W[2 * l + q - 1], (p, n, q, z, out, W[2 * l + q - 1])
    rank = M([r[:-1] for r in W], p).rank()
    assert last[:4] == [p, n, k, rank]
    assert M(W, p).rank() == rank + 1 and last[-1]
    return 2 * k * (k + 1)


def audit(path, limit):
    from pathlib import Path

    count = pairs = entries = 0
    last = 0
    bits = []
    data = Path(path).read_text().splitlines()
    for line, (p, n, inv, B) in zip(data, jobs(limit), strict=True):
        a, b, k, r, w, t = map(int, line.split())
        assert (a, b, k) == (p, n, (n - 4) // 4)
        assert r == k - 1 and 0 < w <= 2 * k and 0 < t < p, (p, n, r, w, t)
        # p times the generalized Bernoulli number at omega^(n-2).
        mod = p**3
        s = sum(pow(i, p * p * (n - 2), mod) * i * i for i in range(1, p)) % mod
        assert s % (p * p) == 0 and s, (p, n)
        bits.append(s // (p * p))
        entries += 2 * k * (k + 1)
        pairs += 1
        count += p != last
        last = p
    print(count, pairs, entries, min(bits), max(bits))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    mode, exe, upper = sys.argv[1:]
    L = int(upper)
    if mode == "compare":
        checks = [reference(p, n, inv, B, exe) for p, n, inv, B in jobs(L)]
        print(len(checks), sum(checks))
    elif mode == "audit":
        audit(exe, L)
    elif mode == "run":
        with subprocess.Popen([exe], stdin=subprocess.PIPE, text=True) as proc:
            for p, n, inv, B in jobs(L):
                proc.stdin.write(input_line(p, n, B))
            proc.stdin.close()
            assert proc.wait() == 0
    else:
        raise ValueError(mode)
