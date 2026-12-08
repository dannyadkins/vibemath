"""Exact jets of the eight Abelian integrals in cusp divisor coordinates."""

from fractions import Fraction as Q
from itertools import combinations
from jets import forms


def matinv(a):
    n = len(a)
    m = [[Q(x) for x in r] + [Q(j == i) for j in range(n)] for i, r in enumerate(a)]
    for j in range(n):
        k = next((k for k in range(j, n) if m[k][j]), None)
        if k is None:
            raise ValueError()
        m[j], m[k] = m[k], m[j]
        c = m[j][j]
        m[j] = [v / c for v in m[j]]
        for k in range(n):
            if k != j:
                c = m[k][j]
                m[k] = [x - c * y for x, y in zip(m[k], m[j])]
    return [r[n:] for r in m]


def moments(e, N):
    m = len(e)
    p = [[Q(0)] * (N + 1)]
    for k in range(1, N * m + 1):
        v = [Q(0)] * (N + 1)
        if k <= m:
            for t in range(1, N + 1):
                v[t] = -k * e[k - 1][t]
        for j in range(1, min(k - 1, m) + 1):
            for i in range(1, N + 1):
                if not e[j - 1][i]:
                    continue
                for l in range(1, N + 1 - i):
                    if p[k - j][l]:
                        v[i + l] -= e[j - 1][i] * p[k - j][l]
        p.append(v)
    return p


def eval_logs(shapes, e, N):
    chunks = []
    offset = 0
    for coord, m in shapes:
        chunks.append((coord, m, moments(e[offset : offset + m], N)))
        offset += m
    out = []
    for u, v in forms():
        result = [Q(0)] * (N + 1)
        for coord, m, p in chunks:
            a, b, c = coord
            sign = (
                -1
                if sum(i > j for q, i in enumerate(coord) for j in coord[q + 1 :]) % 2
                else 1
            )
            for triple, eps in [(u, 1), (v, -1)]:
                i, j = triple[a], triple[b]
                coeff = Q(eps * sign * (-1 if (j - 19) % 2 else 1))
                for h, k in enumerate(range(i, m * N + 1, 19)):
                    for r in range(1, N + 1):
                        result[r] += coeff * p[k][r] / k
                    coeff *= (Q(j - 19, 19) - h) / (h + 1)
        out.append(result)
    return out


def analyze(shapes, N, free):
    d = sum(m for _, m in shapes)
    cols = []
    for j in range(d):
        logs = eval_logs(shapes, [[0, int(i == j)] for i in range(d)], 1)
        cols.append([r[1] for r in logs])
    axes = [j for j in range(d) if j != free]
    for rows in combinations(range(len(forms())), d - 1):
        try:
            inv = matinv([[cols[j][r] for j in axes] for r in rows])
        except ValueError:
            continue
        if all(k.denominator % 2 for r in inv for k in r):
            break
    else:
        raise RuntimeError("no unit minor")
    e = [[Q(0)] * (N + 1) for _ in range(d)]
    e[free][1] = 1
    for k in range(1, N + 1):
        obs = eval_logs(shapes, e, k)
        for j, row in zip(axes, inv):
            e[j][k] = -sum(val * obs[r][k] for val, r in zip(row, rows))
    obs = eval_logs(shapes, e, N)
    assert all(not any(obs[r]) for r in rows)
    print("shape", shapes, "axes", axes, "rows", rows)
    for i, delta in enumerate(obs):
        print(i, [(k, str(v)) for k, v in enumerate(delta) if v][:3])
    return e, obs
