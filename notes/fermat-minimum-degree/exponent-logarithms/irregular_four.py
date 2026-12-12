"""Bound the depth change at irregular characters by fourth descent."""

from pathlib import Path
import sys
import tempfile
import subprocess
from flint import fmpq, fmpz, nmod_mat as M
from certificate import orbit_blocks, wild, block, high_cusp
from fourth import adjusted
from ninth import inputs, reg, inv, rank, patterns, block_weights, lean_check
from residue_test import digit_rows, shortest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "cyclotomic-reduction"))
from irregular_orbits import certificate as symmetry

EXAMPLES = (
    59,
    67,
    101,
    103,
    131,
    157,
    233,
    257,
    263,
    271,
    283,
    293,
    307,
    347,
    353,
    379,
    389,
)


def exceptional(p):
    return [
        p - 1 - i
        for i in range(2, p - 1, 2)
        if int(fmpq.bernoulli(i).numerator) % p == 0
    ]


def setup(p, depths):
    P = p - 1
    g = P // 2
    data = inputs(p)
    units = M([[pow(a, i, p) - 1 for i in range(2, P, 2)] for a in range(2, g + 1)], p)
    B = units.inv()
    V = B * M([x[1:g] for x, y in data], p)
    scale = {i: int(V[i // 2 - 1, i // 2 - 1]) for i in range(2, P, 2)}
    assert all(V[i, j] == 0 for i in range(g - 1) for j in range(g - 1) if i != j)
    assert {P - i for i in scale if not scale[i]} == set(depths)
    # Supply a witness at a split prime for every locally invisible generator.
    for q in range(2 * p + 1, 10000 * p, 2 * p):
        if not fmpz(q).is_prime():
            continue
        t = (q - 1) // p
        z = next(pow(j, t, q) for j in range(2, q) if pow(j, t, q) != 1)
        logs = {pow(z, j, q): j for j in range(p)}
        dd = [
            logs[
                pow(
                    (2 - pow(z, i, q) - pow(z, -i, q)) * inv(2 - z - inv(z, q), q), t, q
                )
            ]
            for i in range(2, g + 1)
        ]
        C = B * M([[d] for d in dd], p)
        if all(C[(P - k) // 2 - 1, 0] for k in depths) and C[g - 2, 0]:
            break
    else:
        raise ValueError("Missing witness")
    # Check the cubic Frobenius coefficient for all quotients at once.
    a = [logs[pow(i, t, q)] for i in range(1, q)]
    moments = [
        sum(x**i * y ** (3 - i) for x, y in zip(a[1:], reversed(a[1:]))) % p
        for i in range(4)
    ]
    assert moments[0] == moments[3] == 0 and moments[1] == moments[2] != 0
    factor = moments[1] * inv(2, p) * scale[P - 2] * inv(int(C[g - 2, 0]), p) % p

    def R(a, i):
        return pow(a, i, p)

    def eta(a, i):
        return (R(4 * a, i) - R(2 * a, i)) * inv(2, p)

    syms = []

    def add(x, y, L, T):
        X = {i: x(i) % p for i in scale}
        Y = {i: y(i) % p for i in scale}
        assert all(
            L[i // 2] == scale[i] * X[i] % p and T[i // 2] == scale[i] * Y[i] % p
            for i in scale
        )
        syms.append((X, Y, L, T))

    half = inv(2, p)
    for a, (L, T) in enumerate(data, 2):
        add(
            lambda i: R(a, i) - 1,
            lambda i: (R(a + 1, i) + R(a - 1, i) - 2) * half,
            L,
            T,
        )
    for a, (L, T) in enumerate(inputs(p, True), 2):
        add(
            lambda i: eta(a, i) - eta(1, i),
            lambda i: eta((a + 1) * half, i) + eta((a - 1) * half, i) - eta(1, i),
            L,
            T,
        )
    return scale, syms, q, factor


def target(p, k, syms, w=2):
    # Evaluate on e_(-k) wedge e_(-w) using the formal global unit basis.
    P = p - 1
    m = P - k - w
    assert 6 <= m <= P - 6
    cols = [
        (a, b)
        for a in range(2, P, 2)
        for b in range(a + 2, P, 2)
        if (a + b - m) % P == 0
    ]
    idx = cols.index((P - k, P - w))
    rows = []
    for X, Y, L, T in syms:
        row = [(X[i] * Y[j] - X[j] * Y[i]) % p for i, j in cols]
        rows.append(row + [reg(p, k + w - 2, L, T, exterior=False)[1]])
    A, d = M(rows, p).rref()
    assert d == M([row[:-1] for row in rows], p).rank()
    hit = [
        a
        for a in range(d)
        if A[a, idx] and all(A[a, b] == int(b == idx) for b in range(len(cols)))
    ]
    assert len(hit) == 1
    return int(A[hit[0], len(cols)])


def check(p):
    assert p >= 59 and fmpz(p).is_prime()
    P = p - 1
    depths = exceptional(p)
    assert depths and min(depths) >= 8 and max(depths) <= P - 8
    assert all(P - j - 3 != k + 1 for j in depths + [2, 4, 6] for k in depths)
    blocks = orbit_blocks(p)
    mom, group = symmetry(p)
    assert group == sorted((h.degree(), m) for h, m in blocks)
    scale, syms, q, factor = setup(p, depths)
    jumps = [target(p, k, syms) for k in depths]
    assert all(jumps)
    print("jump", p, depths, jumps, q, factor, mom, flush=True)
    N = p - (5 if p % 6 == 5 else 7)
    assert sum(h.degree() * m for h, m in blocks) == N
    if len(blocks) == 1:
        assert blocks[0][0].degree() == N
        print("single", p, N, flush=True)
        return
    r = next(r for r in range(2, p - 2) if wild(p, r) and adjusted(p, r))
    D, A = adjusted(p, r)
    if p in (131, 157, 271, 379, 389):
        _, old = digit_rows(p, r, [h for h, m in blocks])
        small = [(h.degree(), v) for (h, m), v in zip(blocks, old)]
        assert sum(v * m for (h, m), v in zip(blocks, old)) % p == 0
        assert shortest(p, small)[0] == N
        print("one", p, small, flush=True)
        return small

    def correction(k):
        m = P - k - 2
        b = (
            0
            if k == 2
            else -target(p, k, syms) * inv(scale[P - k] * scale[P - 2], p) % p
        )
        return (m * inv(2, p) - (P - 2) + m * b) % p

    C2, C4, C6 = map(correction, [2, 4, 6])
    s = A[6]
    assert C4 != C2 and s == D[4]
    u = (A[8] - s * A[7] - D[6] + s * D[5]) * inv(C4 - C2, p) % p
    assert u == factor * r * (r + 1) % p
    coef = (A[8] - s * A[7] + u * (C6 - C4)) % p
    moves = block_weights(p, r, blocks, coef)
    assert not patterns(p, moves)
    print("weights", p, r, u, C4, C6, coef, moves, flush=True)
    return moves


def standard59():
    p, d = 59, 53
    R = [r for r in range(1, p - 1) if wild(p, r)]
    rows = [
        list(map(int, u))
        for r in R
        for u in block(p, r, [d, d // 2, d // 3], d // 2, 6)
    ]
    A = M(rows, p)
    assert A.nrows() == 270 and A.ncols() == A.rank() == 148
    t = high_cusp(p, d, rows, 30, 53, [r for r in R for _ in range(2)])
    assert t == [
        (30, 41, 125, 125, 113),
        (42, 47, 142, 142, 136),
        (48, 53, 272, 258, 252),
    ]
    print("59 ordinary 270 148", t, flush=True)


def lean(p, moves):
    if moves is None:
        moves = [(p - (5 if p % 6 == 5 else 7), 0)]
    if len(moves[0]) == 3:
        return "NinthCertificates.lean", lean_check(p, moves)
    n, bits = shortest(p, moves)
    assert n == p - (5 if p % 6 == 5 else 7)
    return "OrbitCertificates.lean", (
        f"theorem bound_{p} : Bound {p} {n} {moves} := by\n"
        f"  apply certificate (bits := {hex(bits)})\n"
        f"  decide +kernel\n\n#print axioms bound_{p}\n"
    )


def run():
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
        for p in EXAMPLES:
            moves = check(p)
            file, expected = lean(p, moves)
            assert expected in Path(__file__).with_name(file).read_text()
            if p == 59:
                standard59()
            else:
                rank(exe, p)
    print("All irregular checks passed", len(EXAMPLES))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
