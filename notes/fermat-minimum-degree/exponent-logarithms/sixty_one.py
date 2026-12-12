"""Quotient signatures at 13 for exponent 61."""

from binary import hard
from power_classes import targets, data
from residue_test import bound
from flint import fq_default_ctx, fq_default_poly_ctx
from pathlib import Path
from itertools import product
import tempfile
import subprocess

p = 61
q = 13
f, F, z, C, W, _ = data(p, q)
idx = []
for i in range(1, 31):
    if all((i - u * q**k) % p and (i + u * q**k) % p for u in idx for k in range(f)):
        idx.append(i)
assert f == 3 and len(idx) == 10


def vector(v):
    a = v[12] * pow(12, -1, p) % p
    for i in idx:
        k = i * q % p
        assert (v[min(k, p - k) - 1] - v[i - 1]) % p == (q - 1) * (a + v[i - 1]) % p
    return tuple((a + v[i - 1]) % p for i in idx)


def add(x, y):
    return tuple(None if a is None or b is None else (a + b) % p for a, b in zip(x, y))


def subtract(x, y):
    return tuple(None if b is None else (a - b) % p for a, b in zip(x, y))


def goal():
    _, _, _, w, _ = bound(p)
    T = targets(p, q)
    pairs = [
        (tag, v)
        for tag, v in T.items()
        if not sum(a * b for a, b in zip(tag[0], w)) % p
    ]
    assert len({tag[0] for tag, v in pairs}) == 6
    top = {vector(v) for tag, v in pairs if tag[-1] == 8}
    assert len(top) == 10
    assert all(
        vector([(x + (8 - tag[-1]) * y) % p for x, y in zip(v, W)]) in top
        for tag, v in pairs
    )
    return top


def small(j):
    K = fq_default_ctx(q, j)
    R = fq_default_poly_ctx(K)
    S = fq_default_poly_ctx(F)
    logs = {z**k: k for k in range(p)}
    eta = [z**i + z ** (-i) for i in idx]
    for s, b, c in hard(q, j, p):
        v = s**3 * c + b**3
        w = s * b * c
        u = c**2
        pol = [-2 * v + (s * b) ** 2 + 4 * w - u, v - 5 * w + 3 * u, w - 3 * u, u]
        H = R([1])
        for _ in range(j):
            H *= R(pol)
            pol = [x**q for x in pol]
        h = S([int(x) for x in H.coeffs()])
        yield tuple(None if x == 0 else logs[x**36] for x in map(h, eta))


def prepare():
    T = goal()
    groups = [set() for _ in range(6)]
    groups[0].add((0,) * 10)

    def step(v, j):
        for n in range(j, 6):
            groups[n].update(add(v, b) for b in groups[n - j])

    step(vector(C), 1)
    step(vector(W), 1)
    tests = {j: set() for j in range(1, 5)}
    for j in range(1, 5):
        count = missing = 0
        for v in small(j):
            count += 1
            if None in v:
                missing += 1
                assert j == 3 and v.count(None) == 1
            else:
                tests[j].add(v)
            step(v, j)
        print(j, count, missing, len(groups[j]), flush=True)
    print("group sizes", list(map(len, groups)), flush=True)
    # With parts at most four, split at 3+5 or 4+4. At most two
    # nonstandard cusp triples (incomplete signatures) can occur.
    for m in [3, 4]:
        bymask = {}
        for a in groups[m]:
            mask = tuple(i for i in range(10) if a[i] is None)
            bymask.setdefault(mask, []).append(a)
        other = {}
        for b in groups[8 - m]:
            mask = tuple(i for i in range(10) if b[i] is None)
            other.setdefault(mask, []).append(b)
        for A, v in bymask.items():
            for B, u in other.items():
                pos = [i for i in range(10) if i not in A and i not in B]
                valid = {tuple(b[i] for i in pos) for b in u}
                assert all(
                    tuple((y[i] - a[i]) % p for i in pos) not in valid
                    for a in v
                    for y in T
                )
    print("small places passed", flush=True)
    return T, groups, tests


def inputs(j, T, groups, tests):
    eta = [z**i + z ** (-i) for i in idx]
    theta = F.gen() ** 61
    assert theta**3 == 2
    code = {
        a + b * theta + c * theta**2: a + 13 * b + 169 * c
        for a, b, c in product(range(13), repeat=3)
    }
    assert len(code) == 2197
    rows = [" ".join(str(code[x]) for x in [z] + eta)]
    goal = {subtract(a, b) for a in T for b in groups[8 - j]}
    controls = {
        tuple((j // i) * x % p for x in v)
        for i in tests
        if j % i == 0
        for v in tests[i]
    }
    rows.append(f"{len(goal)} {len(controls)}")
    for x in list(goal) + list(controls):
        rows.append(" ".join(str(a if a is not None else -1) for a in x))
    return "\n".join(rows) + "\n"


def run():
    info = prepare()
    with tempfile.TemporaryDirectory() as tmp:
        for j in range(5, 9):
            exe = Path(tmp) / f"degree{j}"
            subprocess.run(
                [
                    "clang++",
                    "-std=c++17",
                    "-O3",
                    f"-DDEGREE={j}",
                    Path(__file__).with_name("thirteen.cpp"),
                    "-o",
                    exe,
                ],
                check=True,
            )
            subprocess.run([exe], input=inputs(j, *info), text=True, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
