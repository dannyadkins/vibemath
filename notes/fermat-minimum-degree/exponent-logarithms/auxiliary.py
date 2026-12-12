"""Tame relations in one rational variable. Extend the extra symbols beyond 5 and 7."""

from math import isqrt

from flint import fmpz
from flint import nmod_poly as N

from ninth import inv, reg
from quadratic import correction, variable


def relation(q):
    assert q >= 3 and fmpz(q).is_prime()
    R = {(q, i): 1 for i in range(1, q)}

    def add(i, j, v):
        if i < j:
            i, j, v = j, i, -v
        R[i, j] = R.get((i, j), 0) + v

    for d in reversed(range(2, q)):
        for (a, b), v in list(R.items()):
            if a % d == 0:
                add(d, b % d, -v)
            if b % d == 0:
                add(d, a % d, v)
    R = {k: v for k, v in R.items() if v}
    assert all(a > b > 0 for a, b in R)
    return R


def generate(p, q, z):
    g = p // 2
    assert q < g and p % 4 == 3 and pow(q, g, p) == 1
    m = g + 1
    j = m // 2
    t = g + j
    R = relation(q)
    V = 0
    X = N([0, 1], p)
    a, b = 2 + 0 * z, z + 2
    logs = {}

    def log(v, c):
        w = v.derivative().mul_low(v.inverse_series_trunc(p), p)
        return [-(pow(c, p - 1, p * p) - 1) // p % p] + [
            int(w[i - 1]) * iv[i] % p for i in range(1, p)
        ]

    iv = [0] + [inv(i, p) for i in range(1, p)]
    for i in range(1, q + 1):
        logs[i] = log((2 - b) // X, -i * i)
        a, b = b, ((z + 2) * b - a).truncate(p + 1)
    logs[0] = log(0 * X + q, q)
    cols = [(a, (m - a) % (p - 1)) for a in range(0, p - 1, 2) if a < (m - a) % (p - 1)]
    coords = {
        a: [1] + [pow(a, i, p) for i in range(2, p - 1, 2)] for a in range(1, q + 1)
    }
    coords[0] = [0] * g
    W = [0] * len(cols)
    R[1, 0] = 2 * q
    R[q, 0] = -2
    for (a, b), v in R.items():
        U, D = coords[a], coords[b]
        L, T = logs[a], logs[b]
        V += v * (
            reg(p, m - 4, L, T, False)[1]
            + (U[0] * T[t] - D[0] * L[t]) * (iv[t] - iv[j])
        )
        for i, (r, s) in enumerate(cols):
            W[i] += v * (U[r // 2] * D[s // 2] - U[s // 2] * D[r // 2])
    return [v % p for v in W], V % p


def additional(p):
    z = variable(p)
    rows = []
    for q in (11, 13, 17, 19):
        if pow(q, p // 2, p) != 1:
            continue
        a0 = next(
            (
                (q, h, A, b)
                for h in range(1, 12)
                if q**h < 10**11
                for b in range(1, 1 + isqrt(4 * q**h // p))
                if b % q
                and (A := isqrt(4 * q**h - p * b * b)) ** 2 + p * b * b == 4 * q**h
            ),
            None,
        )
        if not a0:
            continue
        digit, w = correction(p, *a0)
        r, V = generate(p, q, z)
        print("witness", p, *a0, digit, w, V, flush=True)
        rows.append(r + [(V + 4 * w) % p])
    return rows
