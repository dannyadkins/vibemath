"""Reconstruct arithmetic rows by the first two divided period operators."""

import sys
import subprocess
from ast import literal_eval
from pathlib import Path
from flint import fmpz, nmod_mat as M, nmod_poly as N
from arithmetic import columns
from cauchy import series
from cup import input_line
from weighted import factorials


def records():
    for line in Path(__file__).with_name("arithmetic.txt").read_text().splitlines():
        *a, tail = line.split(maxsplit=7)
        p, q, k, c, n, gap, flag = map(int, a)
        J, D = literal_eval(tail.replace("] [", "], ["))
        assert not gap and flag
        yield p, k, c, n, J, D


def find_rows(exe, p, B, jobs):
    data = "".join(input_line(p, n, B) for n in jobs)
    output = subprocess.check_output([exe, "--solve"], input=data, text=True)
    out = {}
    for n, line in zip(jobs, output.splitlines(), strict=True):
        a, b, *v = map(int, line.split())
        assert (a, b) == (p, n)
        if len(v):
            assert len(v) == (n - 4) // 4
            out[n] = v
    return out


def assemble(p, n, values, inv, B, F, I):
    m = p + 1 - n
    A = [0] * (p // 2 - 1)
    for s in range(2, m, 2):
        r = m - s
        A[(p - 1 - s) // 2 - 1] = B[s] * B[r] * inv[r] * (F[m] * I[s] * I[r] - 1) % p
    A[(p - 1 - m) // 2 - 1] = B[m] * sum(inv[1 : m + 1]) % p
    for i, x in enumerate(values):
        A[i] = x
        A[(n - 2) // 2 - 2 - i] = -x % p
    assert sum(A) % p == 0
    assert (
        sum(
            x * (pow(2, s, p) - 1) * (pow(3, s, p) - 1)
            for x, s in zip(A, range(p - 3, 0, -2), strict=True)
        )
        % p
        == 0
    )
    return A


def depths(exe):
    checked = 0
    for p, k, c, n, J, D in records():
        if not J:
            continue
        _, inv, B = series(p)
        F, I = factorials(p, inv)
        rows = find_rows(exe, p, B, [h + 4 for h in J])
        for h, goal in zip(J, D, strict=True):
            n = h + 4
            assert n in rows, (p, n)
            r = p - 1 - h
            s = p - 3
            m = r - 2
            assert not B[r] and B[n]
            v = assemble(p, n, rows[n], inv, B, F, I)
            got = 4 * inv[n] * inv[m] * I[r] * I[s] * v[0] % p
            assert got == goal, (p, n, got, goal)
            checked += 1
        print(p, len(rows), checked, flush=True)
    print("depths", checked)


def moments(p, inv, V):
    # Transform each numerator into all its signed moments simultaneously.
    P = p - 1
    g = P // 2
    factors = [int(f) for f, _ in fmpz(P).factor()]
    r = next(x for x in range(2, p) if all(pow(x, P // f, p) != 1 for f in factors))
    powers = [1]
    for _ in range(g - 1):
        powers.append(powers[-1] * r % p)
    t = [pow(r, i * i, p) for i in range(2 * g - 1)]
    b = [inv[x] for x in t[:g]]
    C = N(t, p)
    for _, _, u in V:
        v = [
            (int(u[a - 1]) + int(u[P - a])) * w % p
            for a, w in zip(powers, b, strict=True)
        ]
        R = N(v[::-1], p) * C
        yield [
            -inv[p - 2 * i] * b[i] * int(R[g - 1 + i]) % p for i in range(g - 1, 0, -1)
        ]


def orbits(exe, limit):
    checked = count = 0
    for p, k, c, n, J, _ in records():
        if p > limit:
            break
        T, inv, B = series(p)
        F, I = factorials(p, inv)
        jobs = [a for a in range(8, n + 1, 2) if B[a]]
        rows = find_rows(exe, p, B, jobs)
        V = columns(p, T, inv)
        assert len(V) == k
        U = list(moments(p, inv, V))
        M0 = [i // 2 - 1 for i in J]
        assert M0 == [
            i for i, s in reversed(list(enumerate(range(p - 3, 0, -2)))) if not B[s]
        ]
        H = [[u[i] for u in U] + [0] * len(J) for i in M0]
        L = [m for _, m, _ in V] + [
            (1 + (p // 2 - 1) * (pow(2, p - 1 - h, p) - 1) * (pow(3, p - 1 - h, p) - 1))
            % p
            for h in J
        ]
        scale = [s * inv[B[s]] % p for s in range(p - 3, 0, -2)]
        Y = M([[a * b % p for a, b in zip(u, scale, strict=True)] for u in U], p)
        R = [assemble(p, a, x, inv, B, F, I) for a, x in rows.items()]
        if R:
            W = (M(R, p) * Y.transpose()).tolist()
            H.extend(
                [
                    list(map(int, v)) + [r[i] for i in M0]
                    for r, v in zip(R, W, strict=True)
                ]
            )
        assert all(sum(a * b for a, b in zip(h, L, strict=True)) % p == 0 for h in H)
        rank = M(H, p).rank() - M([h[k:] for h in H], p).rank() if H else 0
        assert rank == k - 1 and c == len(R) == len(jobs), (
            p,
            k,
            rank,
            c,
            jobs,
            list(rows),
        )
        count += 1
        checked += len(R)
        if count % 50 == 0:
            print(count, p, checked, flush=True)
    print("orbit rows", count, checked)


def newton(exe, limit):
    from math import comb

    total = singular = both = checks = 0
    for p, k, c, n, J, _ in records():
        if p > limit:
            break
        _, inv, B = series(p)
        F, I = factorials(p, inv)
        P = p - 1
        H = [0]
        for r in inv[1:]:
            H.append((H[-1] + r) % p)
        jobs = [n for n in range(8, P, 2) if B[n]]
        vals = find_rows(exe, p, B, jobs)
        for n in range(8, P, 2):
            d = n - 2
            m = P - d
            if B[n]:
                if n not in vals:
                    singular += 1
                    continue
                A = assemble(p, n, vals[n], inv, B, F, I)
                total += 1
                lam = 1
            else:
                data = subprocess.check_output(
                    [exe, "--matrix"], input=input_line(p, n, B), text=True
                )
                *W, last = [list(map(int, v.split())) for v in data.splitlines()]
                k = (n - 4) // 4
                N0, r = M([v[:-1] for v in W], p).nullspace()
                assert r == 1 and any(N0[i, 0] for i in range(k))
                A = [0] * (p // 2 - 1)
                for i in range(k):
                    A[i] = int(N0[i, 0])
                    A[d // 2 - 2 - i] = -A[i] % p
                assert sum(A) % p == 0
                assert (
                    sum(
                        a * (pow(2, s, p) - 1) * (pow(3, s, p) - 1)
                        for a, s in zip(A, range(p - 3, 0, -2), strict=True)
                    )
                    % p
                    == 0
                )
                both += 1
                lam = 0
            V = [0] * P
            for s in range(2, m, 2):
                V[s] = -lam * B[s] * B[m - s] * inv[m - s] % p
            for s in range(m + 2, P, 2):
                V[s] = A[(P - s) // 2 - 1]
            for q in (1, 2):

                def value(T):
                    u = sum(
                        V[s] * pow(q, s, p) * comb(T, s) for s in range(2, T + 1, 2)
                    )
                    return (
                        u
                        - lam
                        * inv[2]
                        * pow(q, m, p)
                        * B[m]
                        * comb(T, m)
                        * (H[T] - H[T - m])
                    ) % p

                for T in range(m + 2, P, 2):
                    R = m + P - T
                    c = 1 if q == 1 else 2 + pow(2, m, p) - pow(2, T, p) - pow(2, R, p)
                    assert (value(T) - value(R) - c * V[T]) % p == 0, (p, n, q, T)
                    checks += 1
    print("newton", total, singular, both, checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exe, mode = sys.argv[1:3]
    if mode == "newton":
        newton(exe, int(sys.argv[3]))
    elif mode == "depths":
        depths(exe)
    elif mode == "orbits":
        orbits(exe, int(sys.argv[3]) if len(sys.argv) > 3 else 10000)
    else:
        raise ValueError(mode)
