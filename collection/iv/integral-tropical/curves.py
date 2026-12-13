"""Universal signed tropical curve for a symmetric displacement matrix.
Python 3, standard library. All positions are formal. No floating point.
The period of row i adds D to that whole row of the vertex array.
"""

if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")

from collections import Counter
from fractions import Fraction
from math import comb, gcd
from itertools import product
from pathlib import Path
import json, sys


def bernoulli(g):
    c = [Fraction(1)]
    for j in range(1, g):
        c.append(-sum(comb(j + 1, k) * c[k] for k in range(j)) / (j + 1))
    D = 1
    for a in c:
        D = D * a.denominator // gcd(D, a.denominator)
    h = [int(a * D**i) for i, a in enumerate(c)]
    assert all(a * D**i == h[i] for i, a in enumerate(c))
    h.append(0)  # degree g term is immaterial
    for j in range(1, g + 1):
        assert sum(comb(j, k) * D ** (j - k) * h[k] for k in range(j)) == (
            D if j == 1 else 0
        )
    return D, h


def build(g):
    D, h = bernoulli(g)

    def step(v, i, j, a=1):
        w = list(v)
        w[g * i + j] += a
        return tuple(w)

    def mod(v):
        r = list(v)
        for i in range(g):
            t = v[i * g] // D * D
            for j in range(g):
                r[i * g + j] -= t
        return tuple(r)

    edges = Counter()
    z = (0,) * (g * g)

    # i,j labels the variable. dircode = j for an axis, g for both axes.
    def edge(v, i, j, m, both=False):
        if m:
            edges[mod(v), min(i, j), max(i, j), g if both else j] += m

    def swap(v, i, j, m):
        # boundary A_j e_i + A_i e_j. The last two segments point back.
        edge(v, i, j, m, True)
        edge(step(v, i, j), j, i, -m)
        edge(step(v, j, i), i, j, -m)

    def square(v, i, j, m):
        # boundary A_j^2 e_i
        if not m:
            return
        if i == j:
            edge(step(v, i, j), i, j, m)
            edge(v, i, j, -m)
        else:
            swap(step(v, i, j), i, j, m)
            swap(v, i, j, -m)
            edge(step(v, j, i), i, j, -m)
            edge(v, i, j, m)

    # Apply the D translations in coordinate j last to first.
    # Current polynomial in square-zero variables at each step.
    for i in range(g):
        P = [h[bin(mask).count("1")] for mask in range(1 << g)]
        for j in range(g):
            for mask in range(1 << g):
                if mask >> j & 1:
                    continue
                F = P[mask]
                G = P[mask | 1 << j]
                if not F and not G:
                    continue
                for sub in range(1 << g):
                    if sub & mask != sub:
                        continue
                    s = (-1) ** bin(sub ^ mask).count("1")
                    v = z
                    for k in range(g):
                        if sub >> k & 1:
                            v = step(v, i, k)
                    # Omitted remainder (T_j^D-1-D A_j)F+(T_j^D-1)A_j G
                    for t in range(D):
                        a = s * ((D - 1 - t) * F + G)
                        if a:
                            for k in range(j + 1, g):
                                v = step(v, i, k, D)
                            square(step(v, i, j, t), i, j, a)
                            for k in range(j + 1, g):
                                v = step(v, i, k, -D)
                P[mask | 1 << j] += D * F
        assert P == [
            h[bin(m).count("1")] + (D if bin(m).count("1") == 1 else 0)
            for m in range(1 << g)
        ]
        edge(z, i, i, D)
        for j in range(i):
            swap(z, i, j, D)
    return dict(
        dim=g,
        denominator=D,
        edges=[[list(v), i, j, k, a] for (v, i, j, k), a in sorted(edges.items()) if a],
    )


def verify(record):
    # Recompute endpoints, balancing and both markings from the edge list.
    # No use of the Bernoulli calculation or the construction routines.
    g = record["dim"]
    D = record["denominator"]
    B = Counter()
    M = Counter()
    periods = Counter()
    for v, i, j, k, a in record["edges"]:
        assert 0 <= i <= j < g and k in [i, j, g] and a and len(v) == g * g
        if k == g:
            assert i != j
        assert all(0 <= v[b * g] < D for b in range(g))
        I = [i, j] if k == g else [k]
        w = v[:]
        for b in I:
            w[(i + j - b) * g + b] += 1
        for h in range(g):
            shift = w[h * g] // D
            if not shift:
                continue
            for b in I:
                periods[h, b] += a * shift
            for c in range(g):
                w[h * g + c] -= D * shift
        for b in I:
            B[tuple(v), b] -= a
            B[tuple(w), b] += a
            for c in I:
                M[i, j, b, c] += a
    assert not any(B.values())
    for i, j, b, c in product(range(g), repeat=4):
        assert M[i, j, b, c] == D * int(i == min(b, c) and j == max(b, c))
    assert all(periods[b, c] == int(b == c) for b, c in product(range(g), repeat=2))
    print(
        "rank",
        g,
        "denominator",
        D,
        "segments",
        len(record["edges"]),
        "total absolute weight",
        sum(abs(r[-1]) for r in record["edges"]),
        "all balances, periods and displacements verified",
    )


if __name__ == "__main__":

    root = Path(__file__).resolve().parent
    for g in [1, 2, 3, 4, 5]:
        R = build(g)
        verify(R)
        if g == 4:
            p = root / "fourfold.json"
            if sys.argv[1:] == ["--generate"]:
                p.write_text(json.dumps(R, separators=(",", ":")) + "\n")
            else:
                saved = json.loads(p.read_text())
                assert R == saved
                verify(saved)
