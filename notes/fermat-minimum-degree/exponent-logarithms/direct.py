"""Check the direct standard-disk calculation, including every prefix."""

import subprocess
import sys
from math import comb
from pathlib import Path

from flint import fmpz, nmod_mat


# With --full, work through degree p-2 and test large cusps only
# when each of the two sixth-root clusters has at least two terms.
# With --pencil, test degree p-1 for at least three at each sixth root.
pencil = __name__ == "__main__" and sys.argv[1:2] == ["--pencil"]
full = pencil or (__name__ == "__main__" and sys.argv[1:2] == ["--full"])
if full:
    sys.argv.pop(1)
start_prime = 11 if full else 29
offset = 6 if pencil else 4 if full else 0
bonus = 5 if pencil else offset


def primes(start, stop):
    return [p for p in range(start, stop + 1) if p % 6 == 5 and fmpz(p).is_prime()]


def dimensions(p):
    g = p // 2
    h = g if pencil else g - (1 if full else 3)
    L = g - 6 + bonus
    o = (g + 1) // 3
    return [
        ((g + 1) // 2 + h // 3, 3 * o),
        (g // 2 + h // 3, 3 * o),
        (g + h - h // 3, 6 * o),
        (max(0, L - offset) + L // 2, 3 * ((L - bonus + 5) // 2)),
        (max(0, L - offset) + L // 2, 3 * ((L - bonus + 4) // 2)),
    ]


def audit(line):
    p, *v = map(int, line.split())
    assert len(v) == 10 and p >= start_prime and p % 6 == 5 and fmpz(p).is_prime()
    for i, (r, c) in enumerate(dimensions(p)):
        assert v[2 * i] == r and 0 <= v[2 * i + 1] <= c - r
    return p


def matrices(p):
    """Sum over all triples a+b+c=p in the three original rows."""
    g = p // 2
    h = g if pencil else g - (1 if full else 3)
    L = g - 6 + bonus
    inv2 = pow(2, -1, p)
    # x+y*d where d^2=-3. Twice each component of the sixth-root power.
    units = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]
    C = [[[[0] * 3 for i in range(g)] for j in range(2 * g + h)] for ep in range(2)]
    for a in range(1, p):
        for b in range(1, p - a):
            q = a + b
            c = p - q
            u = a * pow(q, -1, p) % p
            if u > g + 1:
                continue
            # For reflection-restricted cusps, the third entry is stored
            # on its own. Reflection is already imposed on the finite pair.
            for t in range(-1, 2):
                w = comb(q, a) * pow(q, t, p) % p
                for ep in range(2):
                    if a <= g:
                        C[ep][a - 1][u - 2][t + 1] += w
                    if b <= g:
                        C[ep][b - 1][u - 2][t + 1] += (-1) ** ep * w
                    if c <= g:
                        C[ep][g + c - 1][u - 2][t + 1] += (-1) ** (p - a) * w
                x, y = units[(a - b) % 6]
                for j in range(h):
                    for ep in (0, 1):
                        C[ep][2 * g + j][u - 2][t + 1] += w * (
                            x if (j + ep) % 2 == 0 else y
                        )
                    # multiply by a+w'c
                    x, y = (
                        ((2 * a + c) * x + 3 * c * y) * inv2 % p,
                        ((2 * a + c) * y - c * x) * inv2 % p,
                    )

    # Sort reflection pairs inside each orbit in cycle order.
    seen = set()
    reps = [[], []]
    for x in range(2, g + 2):
        if x in seen:
            continue
        y = (x - 1) * pow(x, -1, p) % p
        z = pow(1 - x, -1, p)
        pair = lambda i: min(i, p + 1 - i)
        o = list(dict.fromkeys([x, pair(y), pair(z)]))
        assert len(o) in [2, 3]
        seen.update(o)
        reps[0].append(x - 2)
        reps[1].extend([i - 2 for i in o[:2]])

    for mode in [1, -1, 0]:
        A = C[int(mode < 0)]
        T = reps[int(not mode)]
        rows = []
        for a in range(1, g + 1):
            if mode and (-1) ** (a - 1) != mode:
                continue
            v = 1 if mode else -1 - (-1) ** (a - 1)
            rows.append(
                [
                    (A[a - 1][i][t] + v * A[g + a - 1][i][t]) % p
                    for i in T
                    for t in range(3)
                ]
            )
        for s in range(h):
            if (s % 3 == 2) == bool(mode):
                rows.append([v % p for i in T for v in A[2 * g + s][i]])
        yield rows

    for ep in [0, 1]:
        A = C[ep]
        rows = []
        for a in range(2 if full else 1, L + 1):
            for x in ([a - offset - 1] if a > offset else []) + (
                [2 * g + a // 2 - 1] if a % 2 == 0 else []
            ):
                row = []
                for i in range(ep, L + 4 - bonus, 2):
                    for t in range(3):
                        row.append(
                            sum(
                                u
                                * (1 - u)
                                * pow(2 * u - 1, i, p)
                                * A[x][u - 2][t]
                                * (inv2 if u == g + 1 else 1)
                                for u in range(2, g + 2)
                            )
                            % p
                        )
                rows.append(row)
            cols = 3 * len(range(ep, (max(a, 4) if pencil else a) + 4 - bonus, 2))
            assert nmod_mat([r[:cols] for r in rows], p).rank() == len(rows)
        yield rows


def compare(p, exe, slow):
    data = subprocess.run(
        [exe, str(p), "--dump"], capture_output=True, text=True, check=True
    )
    assert audit(data.stdout) == p
    ref = subprocess.run(
        [slow, str(p), "--dump"], capture_output=True, text=True, check=True
    )
    assert (data.stdout, data.stderr) == (ref.stdout, ref.stderr)
    source = iter(data.stderr.splitlines())
    count = 0
    for rows, (n, m) in zip(matrices(p), dimensions(p), strict=True):
        assert list(map(int, next(source).split())) == [n, m]
        assert rows == [list(map(int, next(source).split())) for i in range(n)]
        assert nmod_mat(rows, p).rank() == n
        count += n * m
    assert not list(source)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1] == "compare":
        print(
            sum(compare(p, *sys.argv[2:]) for p in primes(start_prime, 113)), "entries"
        )
        for p in [293, 503, 1013]:
            lines = [
                subprocess.check_output([exe, str(p)], text=True)
                for exe in sys.argv[2:]
            ]
            assert lines[0] == lines[1] and audit(lines[0]) == p
            print(p, "integer replay")
    elif sys.argv[1] == "audit":
        v = [audit(l) for l in Path(sys.argv[2]).read_text().splitlines()]
        lo = int(sys.argv[4]) if len(sys.argv) == 5 else start_prime
        assert len(sys.argv) in (4, 5) and lo >= start_prime
        assert v == primes(lo, int(sys.argv[3]))
        print(
            len(v),
            "primes",
            sum(2 * (p // 2 - (4 if pencil else 3 if full else 6)) for p in v),
            "prefixes",
        )
    else:
        for p in primes(int(sys.argv[2]), int(sys.argv[3])):
            row = subprocess.check_output([sys.argv[1], str(p)], text=True)
            assert audit(row) == p
            print(row.strip(), flush=True)
