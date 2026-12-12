"""Check the global unit matrix by streamed solves, with direct control tests."""

import subprocess
import tempfile
from array import array
from pathlib import Path

from flint import fmpz
from flint import nmod_mat as M

from auxiliary import additional
from cauchy import series
from lifted import equations, families
from quadratic import find, supplements


def coeffs(p, n, u, cup, F, I, inv, B):
    P = p - 1
    m = P + 2 - n
    out = []
    H = sum(inv[1:n]) % p
    for j in range(3, P, 2):
        s = p - j
        r = (m - s) % P
        b = B[s] * inv[s] % p
        if j < n - 1:
            K = -F[s] * I[P - r] * I[s + r - P] % p
            t = K * u[r // 2] * inv[4] % p
            x = (
                t
                if cup
                else (b * B[r] * (1 + n * inv[r] * (m * inv[2] - r)) + m * F[m] * n * t)
            )
        elif cup:
            x = 0
        else:
            h = H if r == 0 else (F[j] * I[r] * I[n - 1] - 1) * inv[r]
            x = b * B[r] * (1 - (n - 1) * h)
        out.append(x % p)
    return out


def run(p, exe, compare=False):
    _, inv, B = series(p)
    P = p - 1
    g = p // 2
    missing = [i for i in range(2, P, 2) if not B[i]]
    F = [1]
    I = [1]
    for i in range(1, p):
        F.append(i * F[-1] % p)
        I.append(inv[i] * I[-1] % p)
    syms, q = families(p, [P - i for i in missing])
    # Alternate among the three families to collect independent rows early.
    nrows = g - 1
    syms = [syms[nrows * j + i] for i in range(nrows) for j in range(3)]
    data = array("I")
    assert data.itemsize == 4
    for X, Y, L, R in syms:
        data.extend(X[i] for i in range(0, P, 2))
        data.extend(Y[i] for i in range(0, P, 2))
        data.extend(L)
        data.extend(R)
    header = (" ".join(map(str, [p, len(syms), *missing, 0])) + "\n").encode()
    result = subprocess.run(
        [exe], input=header + data.tobytes(), stdout=subprocess.PIPE, check=True
    )
    rows = []
    omit = []
    fixed = []
    C = [(pow(2, s, p) - 1) * (pow(3, s, p) - 1) % p for s in range(P - 2, 0, -2)]
    for n, line in zip(range(6, P, 2), result.stdout.splitlines(), strict=True):
        h, *u = map(int, line.split())
        assert h == n
        cup = n in missing
        extra = []
        if len(u) == 1:
            if n * 2 == p + 1:
                args = [a for q0 in (5, 7) if (a := find(p, q0))]
                if args:
                    extra = list(supplements(p, args))
            row, k = equations(p, n, syms, cup, extra)
            if row is None and 2 * n == p + 1:
                row, k = equations(p, n, syms, cup, extra, additional(p))
            if row is None:
                omit.append((n, k))
                continue
            fixed.append((n, u[0]))
        else:
            assert len(u) == g
            row = coeffs(p, n, u, cup, F, I, inv, B)
            if compare:
                a, k = equations(p, n, syms, cup)
                assert row == a, (n, a, row)
        assert sum(row) % p == 0 and sum(x * y for x, y in zip(row, C)) % p == 0, (p, n)
        rows.append(row)
    U = M([r[2:] for r in rows], p)
    rank = U.rank()
    return p, q, len(missing), len(rows), rank, g - 3 - rank, omit, fixed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    totals = [0, 0, 0]

    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", Path(__file__).with_suffix(".cpp"), "-o", exe],
            check=True,
        )
        for p in range(11, 1000, 2):
            if fmpz(p).is_prime():
                data = run(p, exe, p < 90)
                print(*data, flush=True)
                assert data[3] == data[4] == p // 2 - 3 and data[6] == []
                totals = [totals[0] + 1, totals[1] + data[2], totals[2] + data[3]]
    print("primes, cup rows, rows", *totals)
    assert totals == [164, 81, 37481]
