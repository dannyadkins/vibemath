"""Fourth descent on the real local field. See ninth.md for the proof draft."""

from residue_test import digit_rows, rank
from certificate import orbit_blocks, wild
from fourth import adjusted
from flint import fmpq, fmpz
from pathlib import Path
import subprocess
import tempfile
from flint import nmod_poly as P, nmod_mat as M
from functools import lru_cache


def inv(x, p):
    return pow(x, -1, p)


def Epoly(p):
    g = p // 2
    T = P([0, 1], p * p)
    a, b = P([2], p * p), T + 2
    E = 1 + b
    for _ in range(2, g + 1):
        a, b = b, (T + 2) * b - a
        E += b
    assert E[g] == 1 and all(int(E[j]) % p == 0 for j in range(g))
    return P([int(E[j]) // p for j in range(g)], p)


@lru_cache(1)
def inputs(p, negative_ratio=False, extra=False):
    g = p // 2
    T = P([0, 1], p)
    # E(new T) gives the cyclotomic polynomial with top term removed, divided by p.
    E = Epoly(p)

    def trunc(f):
        return f.truncate(p)

    def evaluate(f, z):
        a = P([], p)
        for c in reversed(f.coeffs()):
            a = trunc(a * z) + c
        return a

    def power(u, n):
        if n == 1:
            return u
        a = power(u, n // 2)
        return trunc(trunc(a * a) * (u if n % 2 else 1))

    u = 1 + 0 * T
    for _ in range(p.bit_length() + 1):
        z = trunc(T * u)
        v = power(u, g - 1)
        d = evaluate(E, z) - trunc(v * u)
        if not d:
            break
        u += trunc(
            d * (g * v - trunc(T * evaluate(E.derivative(), z))).inverse_series_trunc(p)
        )
    assert not d
    a, b = T * 0, T * 0 + 1
    data = []

    def logs(x, A):
        assert int(x[0]) == A % p != 0
        l = (x.derivative() * x.inverse_series_trunc(p)).truncate(p)
        return [(pow(A, p - 1, p * p) - 1) // p * (-1) % p] + [
            int(l[i - 1]) * inv(i, p) % p for i in range(1, p)
        ]

    if negative_ratio:
        a, b = 2 + T * 0, 2 + z
        v = b.inverse_series_trunc(p)
        for n in range(2, g + 1):
            a, b = b, trunc((2 + z) * b) - a
            x = -trunc(b * v)
            data.append((logs(x, -1), logs(1 - x, 2)))
        return data
    for n in range(2, g + 1):
        a, b = b, trunc((2 + z) * b) - a + 2
        if extra:
            u0 = trunc((1 - b) * u * (3 + z).inverse_series_trunc(p))
            data.append((logs(u0, (1 - n * n) * inv(3, p * p)), logs(1 - T * u0, 1)))
        else:
            data.append((logs(b, n * n), logs(1 - b, 1 - n * n)))
    return data


def reg(p, k, L, R, exterior=True):
    g = p // 2
    j = g - k // 2 - 1
    t = g + j

    def wedge(a, b):
        return (L[a] * R[b] - R[a] * L[b]) % p

    low = (
        [(a, b) for a in range(1, g) for b in range(a + 1, g) if (a + b - j) % g == 0]
        if exterior
        else []
    )
    value = wedge(0, j) * inv(2, p) + wedge(1, j - 1) * inv(j, p)
    value -= sum((t - 2 * a) * L[a] * R[t - a] for a in range(1, t)) * inv(2 * t, p)
    value += sum(
        (j - 2 * a) * (L[a + g] * R[j - a] + L[a] * R[j + g - a]) for a in range(1, j)
    ) * inv(2 * j, p)
    return [wedge(a, b) for a, b in low], value % p


def regulator(p, k, data):
    # Last exterior column is (P-k,P-2), opposite the desired orientation.
    tests = [reg(p, k, *z) for z in data]
    W = M([z[0] for z in tests], p)
    WR = M([a + [b] for a, b in tests], p)
    assert W.rank() == WR.rank()
    R, d = WR.rref()
    row = [int(R[d - 1, j]) for j in range(W.ncols())]
    assert row == [0] * (W.ncols() - 1) + [1]
    return (-int(R[d - 1, W.ncols()])) % p


def frobenius(p, r, data, rep=2):
    # Independent scale from split prime Jacobi sums.
    A = M([x[1 : p // 2] for x, y in data], p)
    B = A.inv()
    hits = []
    for q in range(2 * p + 1, 10000 * p, 2 * p):
        if not fmpz(q).is_prime():
            continue
        t = (q - 1) // p
        z = next(pow(j, t, q) for j in range(2, q) if pow(j, t, q) != 1)
        logs = {pow(z, j, q): j for j in range(p)}

        def power_digit(x):
            return logs[pow(x, t, q)]

        dd = [
            power_digit((2 - pow(z, i, q) - pow(z, -i, q)) * inv(2 - z - inv(z, q), q))
            for i in range(2, p // 2 + 1)
        ]
        C = B * M([[d] for d in dd], p)
        u = int(C[p // 2 - 2, 0])
        if not u:
            continue
        yy = [(power_digit(i) + r * power_digit(1 - i)) % p for i in range(2, q)]
        assert sum(yy) % p == sum(x * x for x in yy) % p == 0
        a = sum(x**3 for x in yy) * inv(6, p) % p
        hits.append((q, a * inv(u, p) % p))
        if len(hits) == rep:
            break
    assert len(hits) == rep and len({u for q, u in hits}) == 1 and hits[0][1]
    return hits[0][1]


def coefficients(p, r):
    D, A = adjusted(p, r)
    data = inputs(p)
    u = frobenius(p, r, data)

    def correction(k):
        m = p - 1 - k - 2
        b = 0 if k == 2 else regulator(p, k, data)
        return (m * inv(2, p) - (p - 3) + m * b) % p

    C2, C4, C6 = map(correction, [2, 4, 6])
    assert C4 != C2
    s = A[6]
    assert s == D[4]
    assert (A[8] - s * A[7] - D[6] + s * D[5]) % p == u * (C4 - C2) % p
    coef = (A[8] - s * A[7] + u * (C6 - C4)) % p
    return u, C2, C4, C6, coef


def weighted(p):
    assert p >= 47 and fmpz(p).is_prime()
    assert all(int(fmpq.bernoulli(i).numerator) % p for i in range(2, p - 1, 2))
    blocks = orbit_blocks(p)
    r = next(r for r in range(2, p - 2) if wild(p, r) and adjusted(p, r))
    cf = coefficients(p, r)
    return r, cf, block_weights(p, r, blocks, cf[-1])


def block_weights(p, r, blocks, coef):
    D, A = adjusted(p, r)
    rows, old = digit_rows(p, r, [h for h, m in blocks])

    def evaluate(col):
        v = list(map(int, col))
        t = [(a - b * v[3]) % p for a, b in zip(v, D)]
        z = [(a - b * t[5]) % p for a, b in zip(t, A)]
        assert not any(z[:7])
        return (z[8] - A[6] * z[7]) % p, (z[10] - A[6] * z[9] - coef * z[7]) % p

    sig = [evaluate(v) for v in zip(*rows)]
    assert sig[0] == (0, 0)
    assert [x for x, y in sig[1:]] == old
    moves = [(h.degree() // 6, x, y) for (h, m), (x, y) in zip(blocks, sig[1:])]
    assert all(h.degree() % 6 == 0 for h, m in blocks)
    N = p - (5 if p % 6 == 5 else 7)
    assert sum(h.degree() * m for h, m in blocks) == N
    assert all(
        sum(m * s[j] for (h, m), s in zip(blocks, sig[1:])) % p == 0 for j in [0, 1]
    )
    return moves


def patterns(p, moves):
    # Solve for two multiplicities, allowing arbitrary repetition.
    d = (p - (6 if p % 6 == 5 else 8)) // 6
    pairs = [
        (moves[i][0] * moves[j][0], i, j)
        for i in range(len(moves))
        for j in range(i)
        if (moves[i][1] * moves[j][2] - moves[j][1] * moves[i][2]) % p
    ]
    assert pairs
    _, i, j = min(pairs)
    a, b, c = moves[i]
    l, f, h = moves[j]
    u = inv(b * h - c * f, p)
    rem = [w for w in range(len(moves)) if w not in [i, j]]
    state = [0] * len(moves)

    def solve(t, L, x, y):
        if t == len(rem):
            m, n = (f * y - h * x) * u % p, (c * x - b * y) * u % p
            if m * a + n * l <= L and (m + n or L < d):
                state[i] = m
                state[j] = n
                yield tuple(state)
            return
        idx = rem[t]
        size, v1, v2 = moves[idx]
        for z in range(L // size + 1):
            state[idx] = z
            yield from solve(t + 1, L - size * z, x + v1 * z, y + v2 * z)

    return list(solve(0, d, 0, 0))


CLEARED = (
    61,
    79,
    97,
    109,
    113,
    151,
    179,
    191,
    223,
    227,
    229,
    269,
    281,
    359,
    367,
    373,
    431,
    439,
    443,
    449,
    479,
    499,
    521,
    563,
    571,
    599,
)
REMAINING = {193: 1, 331: 4, 349: 2, 397: 1, 419: 1, 457: 10, 487: 1, 509: 278, 601: 15}


def lean_check(p, moves):
    (_, a, b), (_, c, d) = moves[:2]
    v = inv(a * d - b * c, p)
    r = (-d * v % p, c * v % p)
    s = (b * v % p, -a * v % p)
    return (
        f"theorem bound_{p} : Bound {p} {(p - (5 if p % 6 == 5 else 7)) // 6} {moves} := by\n"
        f"  apply certificate (r := {r}) (s := {s})\n"
        f"  decide +kernel\n\n#print axioms bound_{p}\n"
    )


def run():
    script = Path(__file__).with_name("NinthCertificates.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                Path(__file__).with_name("fast_rank.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        for p in sorted(set(CLEARED) | set(REMAINING)):
            r, cf, moves = weighted(p)
            survivors = patterns(p, moves)
            print(p, r, cf, moves, len(survivors), flush=True)
            assert len(survivors) == REMAINING.get(p, 0)
            if not survivors:
                assert lean_check(p, moves) in script
                rank(exe, p)
    print(
        "All tests passed",
        len(CLEARED),
        "cleared and",
        len(REMAINING),
        "with survivors.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
