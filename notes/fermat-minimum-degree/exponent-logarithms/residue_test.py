"""Apply the sixth equation directly to Frobenius and permutation blocks.
A shortest path with zero residue gives the minimum allowed by this equation.
"""

from certificate import orbit_blocks, wild
from fourth import adjusted, standard_pair, constraints
from flint import fmpq, fmpz, nmod_mat, nmod_poly
from pathlib import Path
import subprocess
import tempfile
from heapq import heappop, heappush

EXACT = (
    41,
    43,
    47,
    53,
    71,
    73,
    83,
    89,
    107,
    127,
    137,
    139,
    163,
    167,
    173,
    181,
    197,
    199,
    211,
    239,
    241,
    251,
    277,
    313,
    317,
    337,
    383,
    503,
    569,
    739,
    823,
    829,
    853,
    859,
    947,
    967,
    983,
    991,
)


def weights(p, r, h):
    # h((1-T)/(1+r)) has reciprocal roots X=1/(1-(1+r)s).
    T = nmod_poly([0, 1], p)
    f = h((1 - T) * pow(1 + r, -1, p))
    assert f[0] != 0
    S = (-T * f.derivative() * f.inverse_series_trunc(p - 1)).truncate(p - 1)
    u = -pow(r, -1, p) % p
    b = (int(S[2]) - int(S[1])) * pow(u * u - u, -1, p) % p
    a = (int(S[1]) - b * u) % p
    return [
        (int(S[j]) - a - b * pow(u, j, p)) * pow(j, -1, p) % p for j in range(1, p - 1)
    ]


def digit_rows(p, r, blocks):
    X = nmod_poly([0, 1], p)
    indices = [i for i in range(1, p) if i + r * i % p < p]
    g = (p - 1) // 2
    assert len(indices) == g
    V = nmod_mat([[pow(i, k, p) for k in range(-1, g - 1)] for i in indices], p)
    M = nmod_mat([weights(p, r, h) for h in [X**2 - X + 1] + blocks], p)
    H = []
    for i in indices:
        j = r * i % p
        f = (X - 1) ** (i - 1) * (X + pow(r, -1, p)) ** (j - 1) * X ** (p - i - j - 1)
        H.append([int(c) for c in f.coeffs()])
        assert len(H[-1]) == p - 2
    rows = (V.inv() * nmod_mat(H, p) * M.transpose()).tolist()
    assert tuple(int(h[0]) for h in rows) == standard_pair(p, r)
    tests = constraints(p, r, rows, 6)
    assert all(not any(v) for v in tests[:5])
    assert tests[5][0] == 0
    return rows, list(map(int, tests[5][1:]))


def signatures(p, r, blocks):
    return digit_rows(p, r, blocks)[1]


def shortest(p, steps):
    # Begin with one nonstandard block. A copy of any block may be
    # appended to any state, even beyond the multiplicity in the line.
    dist = [p + 1] * p
    todo = []

    def lower(x, d):
        if d < dist[x]:
            dist[x] = d
            heappush(todo, (d, x))

    for n, u in steps:
        lower(u, n)
    while todo:
        d, x = heappop(todo)
        if d != dist[x]:
            continue
        for n, u in steps:
            lower((x + u) % p, d + n)
    # These inequalities alone certify the lower bound by induction.
    assert all(dist[u] <= n for n, u in steps)
    assert all(dist[(x + u) % p] <= dist[x] + n for x in range(p) for n, u in steps)
    return dist[0], sum(x << (10 * j) for j, x in enumerate(dist))


def bound(p):
    assert p >= 31 and fmpz(p).is_prime()
    assert all(int(fmpq.bernoulli(i).numerator) % p for i in range(2, p - 1, 2))
    blocks = orbit_blocks(p)
    sizes = [h.degree() for h, m in blocks]
    mult = [m for h, m in blocks]
    total = p - (5 if p % 6 == 5 else 7)
    assert sum(n * m for n, m in zip(sizes, mult)) == total
    r = next(
        r
        for r in range(2, p - 2)
        if wild(p, r) and standard_pair(p, r)[3] and adjusted(p, r) is not None
    )
    values = signatures(p, r, [h for h, m in blocks])
    assert sum(m * a for m, a in zip(mult, values)) % p == 0
    moves = list(zip(sizes, values))
    ans, bits = shortest(p, moves)
    if p in EXACT:
        statement = f"theorem bound_{p} : Bound {p} {ans} {moves} := by"
        script = Path(__file__).with_name("OrbitCertificates.lean").read_text()
        assert statement + "\n" + f"  apply certificate (bits := {hex(bits)})" in script
    assert ans <= total
    return r, sizes, mult, values, ans


def rank(exe, p, all_parameters=False):
    output = subprocess.run(
        [exe, str(p)] + (["--all"] if all_parameters else []),
        check=True,
        text=True,
        capture_output=True,
    ).stdout
    d = p - (6 if p % 6 == 5 else 8)
    head, *cases = output.strip().splitlines()
    assert head.split() == list(
        map(
            str,
            (
                p,
                "ordinary",
                3
                * (
                    (p - 2)
                    if all_parameters
                    else sum(wild(p, r) for r in range(1, p - 1))
                ),
                d + 3 * (d // 2) + d // 3,
            ),
        )
    )
    lo = (p + 1) // 2
    for case in cases:
        q, name, l, h, a, b = case.split()
        assert int(q) == p and name == "interval" and int(l) == lo <= int(h) <= d
        assert int(a) - int(b) == int(h) - int(l) + 1
        lo = int(h) + 1
    assert lo == d + 1
    print(output, end="", flush=True)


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
        for p in EXACT:
            info = bound(p)
            assert info[-1] == p - (5 if p % 6 == 5 else 7)
            print("block test", p, *info, flush=True)
            rank(exe, p)
    print("all tests passed", len(EXACT))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
