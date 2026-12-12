"""Join the finite calculation records, independently checking irregular indices."""

from ast import literal_eval
from math import isqrt
from pathlib import Path
import subprocess
import sys
from flint import nmod_poly as N


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def spectrum(p):
    # The Fourier transform of a -> (a^(p-1)-1)/p at all even indices.
    # Use a primitive root and reduce to one product by 2uv=(u+v)^2-u^2-v^2.
    P = p - 1
    g = P // 2
    factors = [v for v in range(2, P + 1) if P % v == 0 and prime(v)]
    r = next(i for i in range(2, p) if all(pow(i, P // v, p) != 1 for v in factors))
    a = 1
    f = []
    for u in range(g):

        def digit(x):
            return (pow(x, P, p * p) - 1) // p

        f.append((digit(a) + digit(p - a)) * pow(r, -u * u, p) % p)
        a = a * r % p
    assert a == p - 1
    poly = N(f[::-1], p) * N([pow(r, u * u, p) for u in range(2 * g - 1)], p)
    return [int(poly[g - 1 + v]) * pow(r, -v * v, p) % p for v in range(g)]


def records():
    root = Path(__file__).parent
    P = [p for p in range(11, 10000) if prime(p)]
    A = (root / "arithmetic.txt").read_text().splitlines()
    totals = {1: [0] * 4, 5: [0] * 4}
    for p, line in zip(P, A, strict=True):
        *values, tail = line.split(maxsplit=7)
        a, q, k, h, n, gap, depth = map(int, values)
        J, D = literal_eval(tail.replace("] [", "], ["))
        assert (
            a == p
            and 1 <= k <= 17
            and 1 <= h
            and 8 <= n < min(p - 1, 2 * k + 14)
            and n % 2 == 0
        )
        assert (gap, depth) == (0, 1) and len(J) == len(D) and all(0 < x < p for x in D)
        assert (not J and q == 0) or (J and prime(q) and q % (2 * p) == 1)
        F = spectrum(p)
        assert F[1] * 12 % p == p - 1
        assert J == [p - 1 - 2 * v for v in range(1, len(F)) if F[v] == 0]
        if J:
            assert all(F[(x + 4) // 2] for x in (2, 4, 6))
        assert all(4 <= x <= p - 9 and F[(x + 4) // 2] for x in J)
        assert F[n // 2]
        for i, c in enumerate([1, int(bool(J)), len(J), h]):
            totals[p % 6][i] += c
    for residue in (1, 5):
        print(residue, *totals[residue], flush=True)
    covered = [p for p in P if p % 6 == 5]
    for flag, name, end, start in [
        ("--full", "wide.txt", 7700, 11),
        ("--pencil", "pencil.txt", 10000, 11),
    ]:
        subprocess.run(
            [sys.executable, "direct.py", flag, "audit", name, str(end), str(start)],
            cwd=root,
            check=True,
        )
        seen = [int(line.split()[0]) for line in (root / name).read_text().splitlines()]
        assert seen == [p for p in covered if start <= p <= end]
    subprocess.run(
        [sys.executable, "slope.py", "audit", "slope.txt", "10000"],
        cwd=root,
        check=True,
    )
    slopes = [
        list(map(int, s.split())) for s in (root / "slope.txt").read_text().splitlines()
    ]
    assert [r[0] for r in slopes] == P
    assert [sum(v) for v in zip(*slopes, strict=True)][1:] == [5733929, 5731277, 1215]
    assert len(P) == 1225 and len(covered) == 615
    print(len(P), max(P))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    records()
