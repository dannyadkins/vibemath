"""Exact checks for The first exceptional Hodge class. Python 3.9+, no packages.
Run with assertions enabled. No files are read or written.
"""

import hashlib
from math import prod
from itertools import product


def chi(x, y):
    return 1 - 2 * (bin(x & y).count("1") % 2)


def walsh(x):
    z = list(x)
    r = 1
    while r < len(z):
        for j in range(0, len(z), 2 * r):
            for i in range(j, j + r):
                z[i], z[i + r] = z[i] + z[i + r], z[i] - z[i + r]
        r *= 2
    return z


def v2(x):
    assert x
    return (x & -x).bit_length() - 1


def ordering(d, mask):
    u = 1
    seq = []
    for i in range(d - 1):
        seq.append(u)
        u = (u << 1) ^ ((d | mask) if u >= d // 2 else 0)
    assert u == 1 and sorted(seq) == list(range(1, d))
    return seq


def large(k, mask, full=False):
    q = 2**k
    d = q * q
    seq = ordering(d, mask)
    signs = [chi(b % q, b // q) for b in range(d)]
    assert walsh(signs) == [q * x for x in signs]
    positive = [b for b in range(d) if signs[b] * chi(1, b) == 1]
    assert 2 * len(positive) == d + q
    T = {0, 1 + q} | {1 << i for i in range(1, 2 * k)}
    assert T.issubset(positive) and len(T) <= q // 2
    for b in positive:
        if len(T) == q // 2:
            break
        T.add(b)
    for b in T:
        signs[b] *= -1
    D = walsh(signs)
    assert [i for i, x in enumerate(D) if not x] == [1]
    assert max(map(abs, D)) <= 2 * q
    shifts = {i ^ j: i for i, j in zip(seq, seq[1:])}
    assert len(shifts) == d - 2 and 0 not in shifts
    (spare,) = set(range(1, d)) - set(shifts)
    shifts[spare] = 0
    if full:
        for a, j in shifts.items():
            row = walsh(chi(b, j) for b in range(d))
            assert row[j] == d and sum(map(abs, row)) == d

    # The first primitive coordinate is the product of the odd parts.
    w = [0] * d
    w[1] = prod(abs(D[j]) >> v2(D[j]) for j in seq[1:])
    for i, j in enumerate(seq[1:]):
        w[j], rem = divmod(-d * w[seq[i]], D[j])
        assert rem == 0
    for i, j in enumerate(seq[1:]):
        assert w[j] * D[j] == -d * w[seq[i]]
    assert [j for j, x in enumerate(w) if x % 2] == [1]
    K = abs(w[seq[-1]])
    assert K == max(map(abs, w)) and K & (K - 1) == 0
    B = d * sum(map(abs, w)) // 2
    assert K >= (q // 2) ** (d - 2) and d * K // 2 <= B < d * K
    # Check all d rows of the actual sign matrix on the kernel.
    out = [D[j] * w[j] for j in range(d)]
    for a, j in shifts.items():
        out[a ^ j] += d * w[j]
    assert not any(out)
    digest = hashlib.sha256(B.to_bytes((B.bit_length() + 7) // 8, "big")).hexdigest()
    print(
        "k",
        k,
        "dimension",
        d * d,
        "first power 2^" + str(v2(K)),
        "first codimension bits",
        B.bit_length(),
        "sha256 big-endian",
        digest,
    )
    if full:
        print(d * d, "signs checked by transforming every shifted diagonal")


def independent():
    # Smaller matrix test of (1),(2),(7), with synthetic integer diagonal.
    # This part makes no CM-type assertion. It checks both group actions.
    d = 8
    P = range(d)
    cols = ordering(d, 3)
    w = [0] * d
    for i, j in enumerate(cols):
        w[j] = (-4) ** i
    Z = [[0] * d for _ in P]
    for i in P:
        Z[i][i] = 0 if i == 1 else 2
    for j, l in zip(cols, cols[1:]):
        Z[l][j] = d
    assert all(sum(t * u for t, u in zip(row, w)) == 0 for row in Z)
    # The coefficients of d times the matrix Z.
    z = {
        (a, b): sum(chi(j, b) * Z[j ^ a][j] for j in P) for a, b in product(P, repeat=2)
    }

    def translate(h, p, r):
        return {(a ^ p, b ^ r): chi(r, a) * x for (a, b), x in h.items()}

    def lift(t):
        return {
            (a, b): sum(t[j ^ a] * w[j] * chi(j, b) for j in P)
            for a, b in product(P, repeat=2)
        }

    h0 = lift([1] + [0] * (d - 1))
    orbit = set()
    for p, r in product(P, repeat=2):
        u = translate(z, p, r)
        assert sum(h0[j] * u[j] for j in u) == 0
        h = translate(h0, p, r)
        assert h == lift([int(l == p) for l in P])
        orbit.add(tuple(h.values()))
        orbit.add(tuple(-x for x in h.values()))
    assert len(orbit) == 2 * d

    def walsh_norm(t):
        norm1 = norminf = 0
        for a in P:
            x = walsh(t[j ^ a] * w[j] for j in P)
            norm1 += sum(map(abs, x))
            norminf = max(norminf, *map(abs, x))
        return norm1, norminf

    count = 0
    for t in product([-1, 0, 1], repeat=d):
        if not any(t):
            continue
        l, s = walsh_norm(t)
        assert s >= max(map(abs, w))
        assert (l == d * sum(map(abs, w))) == (sum(map(abs, t)) == 1)
        assert l >= d * sum(map(abs, w))
        count += 1
    print("Matrix model", len(orbit), "signed minima and", count, "nonzero vectors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions execute.")
    independent()
    large(5, 9, True)
    large(6, 83)
    large(7, 43)
