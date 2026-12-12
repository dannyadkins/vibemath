"""Eliminate a fixed number of cusp digits using the low powers at the nonsplit center."""

from functools import lru_cache
from math import comb, factorial

from flint import fmpq as Q
from flint import fmpq_poly as Poly
from flint import fmpz, fmpz_mat


@lru_cache(4)
def block(m, four=False):
    L = m + 10
    w = Poly([0, 1])
    one = 1 + 0 * w
    z = w / 3
    for _ in range(L // 3 + 2):
        z = ((1 - z**3).truncate(L) / 3).integral()
    G = z.integral()
    powers = [one]
    for _ in range(L):
        powers.append((powers[-1] * G).truncate(L))
    # Indices before the first possible reflected column.
    rows = {
        t: range(6 if t == -3 else 3, m + (4 if four else 8) - 2 * t)
        for t in ((-3, -1, 0, 1) if four else (-1, 0, 1))
    }
    cols = []
    for s in range(m + 9):
        col = []
        for t, indices in rows.items():
            e = s + t
            raw = [Q(0)] * L
            if e >= 0:
                for k in range(min(e, L - 1 - s) + 1):
                    raw[s + k] = factorial(e) * comb(e + k, k) * powers[k][e + k]
            col.extend(raw[j] - raw[j - 3] for j in indices)
        if any(col):
            cols.append(col)

    # clear denominators per column
    def clear(a):
        from math import lcm

        d = lcm(*(int(v.denominator) for v in a))
        return [int(v * d) for v in a]

    cusp = []
    phi = []
    for a in range(1, m + 1):
        # binom(a v-1,a-1), v=1/2 + delta*(1+Z)/(2*(1-Z)), divided by delta in even a
        b = one
        for i in range(1, (a + 1) // 2):
            b *= (-(3 * a * a)) * (1 + w) ** 2 - (a - 2 * i) ** 2 * (1 - w) ** 2
        if not a % 2:
            b *= 1 + w
        assert b.degree() <= a - 1
        col = []
        phi = []
        for t, indices in rows.items():
            # Q_{a,t}=Z/(1-Z) times (-a)^t * P_a / (1-Z)^(a+t)
            if a + t + 1 <= 0:
                den = w * (1 - w) ** (-(a + t + 1))
            else:
                den = Poly([0] + [comb(k + a + t, k) for k in range(L - 1)])
            f = b * den * Q(-a) ** t
            col.extend(f[j] - f[j - 3] for j in indices)
            phi.extend((1 + t - j) % 3 for j in indices)
        cusp.append(clear(col))
    return [clear(col) for col in cols], cusp, phi


def reduce(m):
    J, C, phi = block(m)
    assert all(len({phi[i] for i, a in enumerate(col) if a}) == 1 for col in J)
    blocks = []
    for d in range(3):
        rows = [i for i, a in enumerate(phi) if a == d]
        mat = fmpz_mat([[v[i] for v in J + C] for i in rows])
        h = mat.hnf()
        B = [r[len(J) :] for r in h.tolist() if not any(r[: len(J)]) and any(r)]
        blocks.append(B)
    return blocks


def check(blocks, m, b):
    a = m - b
    L = []
    for i, B in enumerate(blocks):
        L.extend([[0] * (i * b) + r[:b] + [0] * ((2 - i) * b) + r[b:a] for r in B])
    n = a + 2 * b
    h = fmpz_mat(L).hnf()
    t = fmpz(1)
    for i in range(n):
        u = h[i, i]
        if u <= 0:
            return fmpz(0)
        t *= u
    for p in range(2, m + 26):
        while not t % p:
            t //= p
    return t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    summed = 0
    for m in range(1, 47):
        B = reduce(m)
        for b in range(m // 2 + 1):
            residual = check(B, m, b)
            assert residual == 1, (m, b, residual)
            summed += 1
        print(m, [len(L) for L in B], "cumulative", summed, flush=True)
