"""Exact checks for the upper-half symmetry criterion."""

from math import comb, gcd
from random import Random
from flint import fmpz


def reflect(p):
    """The two reflected equations isolate the monomial columns."""
    g = p // 2
    P = p - 1
    H = [0]
    for i in range(1, p):
        H.append((H[-1] + pow(i, -1, p)) % p)
    assert all(H[P - m] == H[m] for m in range(1, p))
    assert (H[g - 2] - H[g]) % p
    total = 0
    for b in range(1, g - 1, 2):
        f = [pow(i, b, p) for i in range(p)]
        h = [
            sum((-1) ** (i - 1) * comb(m, i) * f[i] for i in range(1, m + 1)) % p
            for m in range(1, p)
        ]
        assert not any(h[b:])
        assert all(f[m] == p - f[p - m] for m in range(1, p))
        total += P - 2 * b
    return total


def rescale(p, exps, N, c):
    P = p - 1
    r = len(exps)
    assert len(set(exps)) == r and all(c)
    t = [b - exps[0] for b in exps]
    bins = {}
    for i in range(N ** (r - 1) + 1):
        a = [(i * v) % P for v in t]
        box = tuple(N * u // P for u in a)
        if box in bins:
            j, prev = bins[box]
            break
        bins[box] = (i, a)
    else:
        raise AssertionError
    k = i - j
    d = gcd(k, P)
    u = [x - y for x, y in zip(a, prev)]
    assert 1 <= d <= k <= N ** (r - 1)
    assert all(
        (z - k * v) % P == 0 and z % d == 0 and N * abs(z) < P for v, z in zip(t, u)
    )
    blocks = [[i for i in range(r) if u[i] == s] for s in set(u)]
    w = min(map(len, blocks))
    nodes = {pow(z, k, p) for z in range(1, p)}
    assert len(nodes) * d == P
    unseen = set(range(1, p))
    active = set()
    roots = set()
    while unseen:
        x = min(unseen)
        X = {x * a % p for a in nodes}
        unseen -= X
        if any(sum(c[i] * pow(x, t[i], p) for i in I) % p for I in blocks):
            active |= X
            Y = {
                y for y in X if sum(a * pow(y, b, p) for a, b in zip(c, exps)) % p == 0
            }
            assert len(Y) * d <= max(u) - min(u)
            roots |= Y
        else:
            assert all(
                sum(a * pow(y, b, p) for a, b in zip(c, exps)) % p == 0 for y in X
            )
    assert len(active) * w >= P
    assert len(roots) * N < 2 * P
    size = len(active)
    for L in [1, 2, p // 4, p // 2]:
        # Unnormalized additive triangle, centered between g and g+1 up to 1/2.
        mass = sum(L - abs(j) for j in range(1 - L, L) if p // 2 + j in active)
        assert (mass * P - size * L * L) ** 2 <= L * L * p * d * size * (P - size)
    return 0 if d == 1 else 1 if len(blocks) == r else 2 if active else 3


def binary(p):
    P = p - 1
    if p < 11:
        return 0
    g = p // 2
    # Check the stronger square root test at its shortest permitted interval.
    L = next(x for x in range(2, g) if x * x > p)
    rows = [[1] * g]
    for i in range(g - L + 1, g + L + 1):
        rows.append([pow(i, j, p) for j in range(1, P, 2)])
    # The ratio of any two columns is nonconstant on the interval.
    v = list(zip(*rows[1:]))
    assert len({tuple(a * pow(x[0], -1, p) % p for a in x) for x in v}) == g
    return g * (g - 1) // 2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rng = Random(20261213)
    counts = [0] * 4
    primes = [p for p in range(11, 251) if fmpz(p).is_prime()]
    print("reflected terms", sum(reflect(p) for p in primes if p < 90), flush=True)
    print("character pairs", sum(binary(p) for p in primes), flush=True)
    for p in primes:
        P = p - 1
        for r in range(2, 6):
            for N in [2, 3, 5, 7, 10]:
                for _ in range(3):
                    exps = rng.sample(range(1, P, 2), r)
                    c = [rng.randrange(1, p) for _ in range(r)]
                    if _ == 0:
                        c[-1] = (-sum(c[:-1])) % p or 1
                    counts[rescale(p, exps, N, c)] += 1
    print("rescaling cases", counts)
    assert all(counts[:3])
