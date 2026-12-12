"""Exponent 71 at q=5. Use the 271 padded targets and one index per orbit."""

from binary import line, hard
from power_classes import data, targets
from flint import fq_default_ctx, fq_default_poly_ctx
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import tempfile

P, Q = 71, 5
idx = []
for i in range(1, 36):
    if all((i - j * Q**n) % P and (i + j * Q**n) % P for j in idx for n in range(5)):
        idx.append(i)
assert len(idx) == 7


def back(v):
    a = v[4] * pow(4, -1, P) % P
    return tuple((v[i - 1] + a) % P for i in idx)


def plus(v, w):
    return tuple(None if a is None or b is None else (a + b) % P for a, b in zip(v, w))


def minus(v, w):
    return tuple((a - b) % P for a, b in zip(v, w))


def padded():
    t = targets(P, Q)
    full = {back(v) for k, v in t.items() if k[-1] == 10}
    _, _, _, _, w, _ = data(P, Q)
    for k, v in t.items():
        assert back([(a + (10 - k[-1]) * b) % P for a, b in zip(v, w)]) in full
    assert len(t) == 808
    print("padded signatures", len(full), "indices", idx, flush=True)
    return full


def signatures(j):
    f, F, z, _, _, _ = data(P, Q)
    logs = {z**i: i for i in range(P)}
    etas = [z**i + z ** (-i) for i in idx]
    R = fq_default_poly_ctx(fq_default_ctx(Q, j))
    A = fq_default_poly_ctx(F)
    points = hard if j == 5 else line
    for s, b, c in points(Q, j, P):
        v = s**3 * c + b**3
        w = s * b * c
        u = c**2
        pol = [-2 * v + (s * b) ** 2 + 4 * w - u, v + 3 * u, w - 3 * u, u]
        H = R([1])
        for _ in range(j):
            H *= R(pol)
            pol = [x**Q for x in pol]
        h = A([int(H[i]) for i in range(H.degree() + 1)])
        assert not h.is_zero()
        yield tuple(None if x == 0 else logs[x**44] for x in map(h, etas))


def small(T):
    _, _, _, C, W, _ = data(P, Q)
    G = [set() for i in range(7)]
    G[0].add((0,) * 7)

    def step(j, v):
        for a in range(j, 7):
            G[a].update(plus(v, x) for x in G[a - j])

    step(1, back(C))
    step(1, back(W))
    partial = []
    counts = [0]
    for j in range(1, 10):
        if j > 5:
            bad = {minus(v, x) for v in T for x in G[10 - j]}
        n = 0
        for v in signatures(j):
            n += 1
            if None in v:
                assert j == 5 and v.count(None) == 1
                partial.append(v)
            elif j <= 5:
                step(j, v)
            else:
                assert v not in bad, (j, v)
        counts.append(n)
        if j != 5:
            assert (
                sum(k * v for k, v in enumerate(counts) if k and j % k == 0) == Q**j - 1
            )
        print("degree", j, "places outside the centers", n, flush=True)
        if j == 5:
            print(
                "complete sets",
                list(map(len, G)),
                "partial places",
                len(partial),
                flush=True,
            )
            assert len(partial) == 7
            for v in T:
                for k in [4, 5]:
                    assert all(minus(v, x) not in G[10 - k] for x in G[k])
                for a in partial:
                    assert not any(
                        all(
                            t is None or (t + u - z) % P == 0
                            for t, u, z in zip(a, b, v)
                        )
                        for b in G[5]
                    )
                for a, b in combinations_with_replacement(partial, 2):
                    assert not all(t is None or t == z for t, z in zip(plus(a, b), v))
            print("degrees through 5 verified", flush=True)
    print("degrees through 9 verified", flush=True)


def ten(T):
    _, F, z, _, _, _ = data(P, Q)
    a = F.gen()
    assert a**5 == a + 2 and a**44 == z
    assert idx == [1, 2, 3, 6, 7, 9, 18]
    controls = {plus(v, v) for v in signatures(5) if None not in v}
    print("control signatures", len(controls), flush=True)
    rows = [f"{len(T)} {len(controls)}"]
    rows += [" ".join(map(str, v)) for v in sorted(T) + sorted(controls)]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "ten"
        subprocess.run(
            [
                "c++",
                "-std=c++17",
                "-O3",
                Path(__file__).with_name("ten.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        subprocess.run([exe], input="\n".join(rows) + "\n", text=True, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    T = padded()
    ten(T)
    small(T)
