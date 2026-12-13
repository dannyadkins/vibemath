"""Finite stress tests for Frobenius return and rank arguments. Standard library."""

from collections import Counter
from itertools import product, combinations
from math import comb
from random import Random
from fractions import Fraction as Q


def mul(x, y, p):
    a, b, c, d = x
    e, f, g, h = y
    return (
        (a * e + b * g) % p,
        (a * f + b * h) % p,
        (c * e + d * g) % p,
        (c * f + d * h) % p,
    )


def sl(p):
    return [
        x for x in product(range(p), repeat=4) if (x[0] * x[3] - x[1] * x[2]) % p == 1
    ]


I = (1, 0, 0, 1)


def ordered(xs, p):
    y = I
    for x in xs:
        y = mul(x, y, p)
    return y


def power(x, n, p):
    return ordered([x] * n, p)


def project(x, p):
    u = next(i for i in x if i)
    return tuple(a * pow(u, -1, p) % p for a in x)


def returns():
    total = 0
    for p in (3, 5):
        H = sl(p)
        for c in (1, 2, 3):
            if p == 5 and c == 3:
                continue
            matrices = [(1, 1, 0, 2), (2, 0, 1, 1), (0, 1, -2, 0)][:c]
            for j in (1, 2, 3):
                seen = Counter()
                for xs in product(H, repeat=c):
                    path = [mul(a, b, p) for a, b in zip(xs, matrices)]
                    whole = [
                        tuple(v * (-1 if i % 3 == 0 else 1) % p for v in path[i % c])
                        for i in range(c * j)
                    ]
                    t = ordered(whole, p)
                    assert project(t, p) == project(power(ordered(path, p), j, p), p)
                    seen[project(t, p)] += 1
                    total += 1
                fixed = ordered(matrices, p)
                theory = Counter(project(power(mul(x, fixed, p), j, p), p) for x in H)
                assert seen == Counter(
                    {k: v * len(H) ** (c - 1) for k, v in theory.items()}
                )
    print(total, "noncommutative circuit returns, including central signs")
    H = sl(7)
    full = Counter(project(x, 7) for x in H)
    squares = Counter(project(power(x, 2, 7), 7) for x in H)
    assert len(squares) < len(full)
    print(
        "Linked swap example in PSL2(7):",
        len(squares),
        "possible squares versus",
        len(full),
        "elements",
    )


def roots(g):
    B = [[int(i == j) for j in range(g)] for i in range(g)]
    return {
        tuple(c * x + d * y for x, y in zip(B[i], B[j]))
        for i in range(g)
        for j in range(g)
        for c, d in product((-1, 1), repeat=2)
        if i != j or c == d
    }


def rootspan():
    total = 0
    for g in (1, 2, 3, 4):
        R = roots(g)
        pos = [a for a in R if a > tuple(-x for x in a)]
        assert len(pos) == g * g
        i0 = {a: i for i, v in enumerate(pos) for a in (v, tuple(-x for x in v))}
        rules = {
            (1 << i0[a] | 1 << i0[b], 1 << i0[c])
            for a, b in product(R, repeat=2)
            for c in [tuple(x + y for x, y in zip(a, b))]
            if c in R
        }
        cnt = 0
        for mask in range(1 << len(pos)):
            if any(mask & xy == xy and not mask & z for xy, z in rules):
                continue
            # Standard weights form a connected graph exactly when the root
            # spaces can link them all. No proper closed subsystem should pass.
            weights = [
                tuple(sign * int(i == j) for j in range(g))
                for i in range(g)
                for sign in (-1, 1)
            ]
            seen = {weights[0]}
            while True:
                new = seen | {
                    w
                    for w in weights
                    for v in seen
                    if v != w and mask & (1 << i0[tuple(x - y for x, y in zip(w, v))])
                }
                if new == seen:
                    break
                seen = new
            assert (len(seen) == 2 * g) == (mask == 2 ** len(pos) - 1)
            cnt += 1
        total += cnt
    print(total, "closed symmetric root subsets tested in types C1 through C4")


def determinant():
    # Minimize degree sum for m distinct monomials per residue class.
    rng = Random(821991)

    def cost(r, n):
        t = 0
        while comb(t + r, r) < n:
            t += 1
        return t * n - comb(t + r, r + 1)

    cnt = 0
    for r in range(1, 10):
        for _ in range(500):
            bins = rng.randrange(1, 10)
            a = [rng.randrange(0, 500) for j in range(bins)]
            m = sum(a)
            k, u = divmod(m, bins)
            lower = (bins - u) * cost(r, k) + u * cost(r, k + 1)
            assert sum(cost(r, n) for n in a) >= lower
            assert (lower + m) ** r * bins * (2 * r) ** r >= m ** (r + 1)
            cnt += 1
    print(cnt, "smooth-class valuation and convexity checks")


def tensor():
    # The actual six-dimensional obstruction has torus rank two. For the
    # standard symplectic torus, three squared coordinates are independent.
    vec = [(i, j) for i in (-1, 1) for j in (-1, 0, 1)]
    ratios = {tuple(a - b for a, b in zip(x, y)) for x, y in product(vec, repeat=2)}
    det = lambda v, w: v[0] * w[1] - w[0] * v[1]
    maxcoeff = 0
    for x, y, z in product(ratios, repeat=3):
        a, b, c = det(y, z), det(z, x), det(x, y)
        assert all(a * x[i] + b * y[i] + c * z[i] == 0 for i in (0, 1))
        maxcoeff = max(maxcoeff, abs(a), abs(b), abs(c))
        if a == b == c == 0:
            assert (0, 0) in (x, y, z) or any(
                all(s * x[i] == t * y[i] for i in (0, 1))
                for s, t in product((-2, -1, 1, 2), repeat=2)
            )
    print(len(ratios) ** 3, "tensor ratio triples tested, maximal minor", maxcoeff)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    returns()
    rootspan()
    determinant()
    tensor()
    print("All checks passed")
