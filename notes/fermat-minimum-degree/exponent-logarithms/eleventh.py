"""Sixth and eighth descent, with up to four congruences on specialization multiplicities."""

from pathlib import Path
from functools import lru_cache
from math import factorial
import subprocess
import tempfile
from flint import fmpz, nmod_mat as M
from certificate import orbit_blocks, wild
from fourth import adjusted
from irregular_four import exceptional, setup, symmetry, target
from residue_test import digit_rows, rank
from ninth import inv, patterns

EXAMPLES = (
    149,
    193,
    311,
    331,
    349,
    397,
    401,
    409,
    419,
    421,
    433,
    457,
    461,
    463,
    467,
    487,
    491,
    509,
    523,
    541,
    547,
    557,
    577,
    587,
    593,
    601,
)


def frobenius(p, r, q, scale, u, depth):
    P = p - 1
    A = M([[pow(a, i, p) - 1 for i in range(2, P, 2)] for a in range(2, p // 2 + 1)], p)
    t = (q - 1) // p
    z = next(pow(j, t, q) for j in range(2, q) if pow(j, t, q) != 1)
    logs = {pow(z, j, q): j for j in range(p)}

    def dig(x):
        return logs[pow(x, t, q)]

    dd = [
        dig((2 - pow(z, i, q) - pow(z, -i, q)) * inv(2 - z - inv(z, q), q))
        for i in range(2, p // 2 + 1)
    ]
    V = A.inv() * M([[d] for d in dd], p)
    L = [(dig(i) + r * dig(1 - i)) % p for i in range(2, q)]
    assert all(sum(t**n for t in L) % p == 0 for n in [1, 2, 4])
    coeffs = {}
    if depth == 8:
        assert (
            sum(t**6 for t in L) * inv(720, p) % p
            == -((sum(t**3 for t in L) * inv(6, p)) ** 2) * inv(2, p) % p
        )
    for j in range(2, depth, 2):
        f = factorial(j + 1)
        power = int(V[(P - j) // 2 - 1, 0])
        coeff = (
            sum(t ** (j + 1) for t in L) * inv(f, p) * scale[P - j] * inv(power, p) % p
        )
        if j == 2:
            assert coeff == u
        assert coeff
        coeffs[j] = coeff
    return coeffs


def weights(p, r=2, depth=None):
    if depth is None:
        depth = 8 if p == 311 else 6
    assert depth in (6, 8)
    assert p >= 149 and fmpz(p).is_prime() and wild(p, r)
    P = p - 1
    J = exceptional(p)
    assert all(12 <= k <= P - 14 for k in J)
    assert all(P - k - 3 != j + 1 for k in J + [2, 4, 6, 8] for j in J)
    if depth == 8:
        assert all(P - 10 - 3 != j + 1 for j in J)
    blocks = orbit_blocks(p)
    moments, group = symmetry(p)
    assert group == sorted((h.degree(), m) for h, m in blocks)
    scale, syms, q, factor = setup(p, J)
    jumps = [target(p, k, syms) for k in J]
    assert all(jumps)
    u = factor * r * (r + 1) % p
    coeffs = frobenius(p, r, q, scale, u, depth)

    @lru_cache(None)
    def correction(w, k):
        m = P - w - k
        if w == k:
            return inv(2, p)
        if w > k:
            return (1 - correction(k, w)) % p
        b = target(p, k, syms, w)
        return (
            m * inv(2, p) - (P - w) - m * b * inv(scale[P - k] * scale[P - w], p)
        ) % p

    D, A = adjusted(p, r)
    odds = list(range(1, depth, 2))

    def form(k, Z, j):
        def coord(n, i):
            return Z[k + 1 + n - i] if n >= i else 0

        return [
            (
                coord(j, i)
                - sum(
                    coeffs[a] * correction(a, k + j - 1 - a) * coord(j - 1 - a, i)
                    for a in range(2, j, 2)
                )
            )
            % p
            for i in range(depth)
        ]

    refs = [form(k, Z, j) for k, Z in [(2, D), (4, A)] for j in odds]
    # Set h0=1 and use the freedom in the last two entries to put h_(depth-2)=0.
    reduced, rank0 = M(
        [row + [0] for row in refs]
        + [[1] + [0] * (depth - 1) + [1], [0] * (depth - 2) + [1, 0, 0]],
        p,
    ).rref()
    assert rank0 == depth and reduced[depth - 1, depth - 1]
    h = [int(reduced[i, depth]) for i in range(depth)]

    def evaluate(k, Z, j):
        return sum(a * b for a, b in zip(h, form(k, Z, j))) % p

    assert h[0] == 1 and h[1] == -A[6] % p and D[4] == A[6]
    for k, Z in [(2, D), (4, A)]:
        assert all(not evaluate(k, Z, j) for j in odds)
    for j in range(2, depth - 2, 2):
        assert sum(h[i] * D[3 + j - i] for i in range(j + 1)) * u % p == coeffs[j + 2]
    rows, old = digit_rows(p, r, [a for a, m in blocks])
    sig = []
    for x in zip(*rows):
        t = [(int(a) - b * int(x[3])) % p for a, b in zip(x, D)]
        Z = [(a - b * t[5]) % p for a, b in zip(t, A)]
        assert not any(Z[:7])
        sig.append(tuple(evaluate(6, Z, j) for j in odds))
    assert not any(sig[0]) and [x[0] for x in sig[1:]] == old
    assert all(
        sum(m * v[j] for (a, m), v in zip(blocks, sig[1:])) % p == 0
        for j in range(len(odds))
    )
    assert all(a.degree() % 6 == 0 for a, m in blocks)
    assert sum(a.degree() * m for a, m in blocks) == p - (5 if p % 6 == 5 else 7)
    moves = [(a.degree() // 6, *value) for (a, m), value in zip(blocks, sig[1:])]
    print("data", p, q, coeffs, J, jumps, h, flush=True)
    return moves


def check(p):
    moves = weights(p)
    print("blocks", p, moves, flush=True)
    if len(moves) == 2:
        a, b = moves
        assert a[1] and b[1] and (a[1] + b[1]) % p == 0
    else:
        left = patterns(p, [(m[0], m[1], m[2]) for m in moves])
        for i in range(3, len(moves[0])):
            print("remaining", p, i - 1, len(left), flush=True)
            left = [l for l in left if not sum(m * v[i] for m, v in zip(l, moves)) % p]
        assert not left
    return moves


def statement(p, moves):
    M0 = M([m[1:] for m in moves], p).transpose()
    R, d = M0.rref()
    assert 1 <= d <= 4
    assert all(R[i, j] == int(i == j) for i in range(d) for j in range(d))
    assert M0 == M([row[:d] for row in M0.tolist()], p) * M(R.tolist()[:d], p)
    costs = tuple([m[0] for m in moves[:d]] + [1] * (4 - d))
    rest = [
        tuple([moves[j][0]] + [-int(R[i, j]) % p for i in range(d)] + [0] * (4 - d))
        for j in range(d, len(moves))
    ]
    rest.reverse()
    N = (p - (5 if p % 6 == 5 else 7)) // 6
    return (
        f"theorem bound_{p} : Bound {p} {N} {costs} {rest} := by\n"
        f"  apply certificate\n  decide +kernel\n\n#print axioms bound_{p}\n"
    )


def run():
    script = Path(__file__).with_name("HigherCertificates.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        subprocess.run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                Path(__file__).with_name("fast_rank.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        for p in EXAMPLES:
            moves = check(p)
            assert statement(p, moves) in script
            rank(exe, p)
    print("All higher checks passed", len(EXAMPLES))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
