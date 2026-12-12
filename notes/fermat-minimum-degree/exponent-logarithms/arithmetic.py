"""Arithmetic orbit rank and exceptional depth checks at larger exponents."""

import argparse
from pathlib import Path
import tempfile
from flint import fmpz, nmod_poly as N, nmod_mat as M
from cauchy import series, pullback, functional
from irregular_table import check as symmetry
from lifted_rank import coeffs
from weighted import compile_cpp, factorials, values


def witness(p, missing):
    """Detect each missing unit, and the cubic coefficient, at one split prime."""
    if not missing:
        return 0
    for q in range(2 * p + 1, 10000 * p, 2 * p):
        if not fmpz(q).is_prime():
            continue
        t = (q - 1) // p
        z = next(pow(j, t, q) for j in range(2, q) if pow(j, t, q) != 1)
        digit = {pow(z, a, q): a for a in range(p)}
        x = [digit[pow(1 - pow(z, a, q), t, q)] for a in range(1, p)]
        if not all(
            sum(v * pow(a, -i, p) for a, v in enumerate(x, 1)) % p
            for i in missing + [p - 3]
        ):
            continue
        a = [digit[pow(j, t, q)] for j in range(2, q)]
        assert sum(u**3 for u in a) % p == 0
        assert sum(u * u * v for u, v in zip(a, reversed(a))) % p
        return q
    raise ValueError(p)


def columns(p, T, inv):
    z = N([0, 1], p)
    v = z * (1 - z)
    Q = 1 - v
    L = N(inv, p)
    qpart = (L // Q) * Q.derivative()
    scale, factors = T.factor()
    assert scale == 1
    prod = z * 0 + 1
    out = []
    for f, m in factors:
        prod *= f**m
        d = f.degree()
        e = 2 if d == 1 and int(f(27 * inv[4] % p)) == 0 else 1
        H = pullback(f, p)
        A, r = divmod(L, H)
        assert not r
        U = (A * H.derivative() - 3 * d * qpart) * inv[e]
        assert U.degree() < p - 1 and m * e in [1, 2]
        out.append((6 * d // e, m * e, U))
    assert prod == T
    assert sum(c * m for c, m, _ in out) == 6 * T.degree()
    assert any(c >= 6 and m == 1 for c, m, _ in out)
    return out


def check(p, exe):
    T, inv, B = series(p)
    F, I = factorials(p, inv)
    P = p - 1
    missing = [i for i in range(2, P, 2) if not B[i]]
    symmetry(p, missing)
    jumps = [P - i for i in missing]
    q = witness(p, missing)
    V = columns(p, T, inv)
    k = len(V)
    small = [n for n in range(8, min(P, 2 * k + 14), 2) if n not in missing]
    needed = [j + 4 for j in jumps if 8 <= j <= P - 8 and j + 4 not in missing]
    U = values(exe, p, B, I, sorted(set(small + needed)))
    jump = [
        U[j + 4][(P - j) // 2] if j + 4 in needed and j + 4 in U else 0 for j in jumps
    ]
    ok = all(jump) and all(a + 4 not in missing for a in [2, 4, 6])
    # Separate columns for invisible global coordinates. The additive
    # correction makes the signed multiplicity of the entire divisor zero.
    J = list(range(3, P, 2))
    C = [(pow(2, p - j, p) - 1) * (pow(3, p - j, p) - 1) % p for j in J]
    b = 3 * T.degree()
    line = [m for _, m, _ in V] + [
        (1 + (p // 2 - 1) * C[(j - 2) // 2]) % p for j in jumps
    ]
    assert b in (p // 2 - 2, p // 2 - 3)
    H = []

    def add(r, aux):
        w = N(functional(p, inv, r)[::-1], p)
        a = [int((w * u)[p - 2]) for _, _, u in V] + aux
        assert sum(x * y for x, y in zip(a, line, strict=True)) % p == 0, (p, a, line)
        H.append(a)

    for j in jumps:
        add([int(i == j + 1) for i in J], [0] * len(jumps))
    used = []
    for n in small:
        if n not in U:
            continue
        row = coeffs(p, n, U[n], False, F, I, inv, B)
        assert sum(row) % p == sum(x * y for x, y in zip(row, C)) % p == 0, (p, n)
        r = [x * (p - j) * inv[B[p - j]] % p for x, j in zip(row, J)]
        add(r, [row[(j - 2) // 2] for j in jumps])
        used.append(n)
        if len(H) >= k - 1:
            A = M(H, p)
            if A.rank() - M([h[k:] for h in H], p).rank() == k - 1:
                return p, q, k, len(used), n, 0, int(ok), jumps, jump
    A = M(H, p)
    gap = k - 1 - A.rank() + M([h[k:] for h in H], p).rank()
    return p, q, k, len(used), 0, gap, int(ok), jumps, jump


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    a = argparse.ArgumentParser()
    a.add_argument("--start", type=int, default=1001)
    a.add_argument("--stop", type=int, default=10000)
    a.add_argument("--parts", type=int, default=1)
    a.add_argument("--part", type=int, default=0)
    args = a.parse_args()
    assert 0 <= args.part < args.parts
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "weights"
        compile_cpp(exe)
        primes = [p for p in range(args.start, args.stop + 1) if fmpz(p).is_prime()]
        table = Path(__file__).with_suffix(".txt").read_text().splitlines()
        assert [int(row.split()[0]) for row in table] == [
            p for p in range(1001, 10001) if fmpz(p).is_prime()
        ]
        ref = {int(row.split()[0]): row for row in table}
        for p in primes[args.part :: args.parts]:
            data = check(p, exe)
            print(*data, flush=True)
            if p in ref:
                assert data[5:7] == (0, 1)
                assert " ".join(map(str, data)) == ref[p]
