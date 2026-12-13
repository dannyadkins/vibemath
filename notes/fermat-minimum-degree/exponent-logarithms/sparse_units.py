"""Small-support column tests for (264), with no regularity assumption."""

from math import factorial, isqrt
from flint import nmod_poly as Poly


def primes(end):
    sieve = bytearray([1]) * (end + 1)
    for p in range(2, isqrt(end) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((end - p * p) // p + 1)
    return [p for p in range(11, end + 1) if sieve[p]]


def columns(p, depth=10):
    m = min(depth, p - 2)
    inv = [0, 1]
    for j in range(2, p):
        inv.append((-(p // j)) * inv[p % j] % p)
    assert all(j * inv[j] % p == 1 for j in range(1, p))
    half = inv[2]
    P = [0]
    H = 0
    for j in range(1, p):
        H += inv[j]
        P.append((half * inv[j] - H) % p)
    E = Poly(inv[: m + 1], p)
    Q = Poly([pow(factorial(i + 1), -1, p) for i in range(m + 1)], p)
    B = Q.inverse_series_trunc(m + 1)
    # Coefficients from x=1 for the symmetrized condition
    L = Poly([1] * (m + 1), p)
    A = (E * L).truncate(m + 1)
    block = []
    F = L
    for i in range(2, m + 1, 2):
        F = (F * E * E).truncate(m + 1)
        block.append([int(w) for w in (F * B[i]).truncate(m + 1)])
        block[-1] += [0] * (m + 1 - len(block[-1]))
    A = [int(A[i]) for i in range(m + 1)]
    out = {}
    for a in range(2, p // 2 + 1):
        r = inv[a]
        mass = (P[r] - P[1]) % p
        v = [P[j] - P[r * j % p] + mass * (inv[j] + A[j - 1]) for j in range(1, m + 2)]
        # j-1=m can require P_{p-1}, but never P_p
        for i, row in enumerate(block, 1):
            u = pow(a, 2 * i, p) - 1
            for j in range(2 * i, m + 1):
                v[j] += u * row[j]
        assert v[0] % p == 0
        out[a] = [w % p for w in v[1:]]
    if p >= 13:
        assert all((z - x - y) % p == 0 for x, y, z in zip(out[2], out[3], out[6]))
    return out, P, inv


def direct(p, rows, P, inv):
    x = Poly([0, 1], p)
    ell = Poly(inv, p)
    assert (2 * (x - 1) * Poly(P, p) - ell * (x + 1)).is_zero()
    for a, v in rows.items():
        r = inv[a]
        mass = (P[r] - P[1]) % p
        U = Poly([(P[i] - P[r * i % p] + mass * inv[i]) % p for i in range(1, p)], p)
        D = U + U(1 - x)
        assert all(int(D[i]) == w for i, w in enumerate(v, 1))
        u = x**a - 1
        # Clear the two poles and check agreement at one.
        A = 2 * (x * U - mass * ell) * u * (x - 1) - ell * (
            (x + 1) * u - a * (x**a + 1) * (x - 1)
        )
        assert (A % (x - 1) ** (p + 1)).is_zero()


def project(v, p):
    for x in v:
        if x:
            u = pow(x, -1, p)
            return tuple(t * u % p for t in v)
    return None


def test(p, depth):
    rows, P, inv = columns(p, depth)
    points = {project(v, p) for v in rows.values()}
    return None not in points and len(points) == len(rows)


def stronger(p, depth):
    rows, _, _ = columns(p, depth)
    for a in (2, 3):
        v = project(rows.pop(a), p)
        if v is None:
            return False
        j = next(i for i, x in enumerate(v) if x)
        rows = {b: [(x - w[j] * y) % p for x, y in zip(w, v)] for b, w in rows.items()}
    assert not any(rows.pop(6))
    points = {project(v, p) for v in rows.values()}
    return None not in points and len(points) == len(rows)


if __name__ == "__main__":
    import sys

    bad = []
    extra = []
    small = 0
    count = 0
    for p in primes(int(sys.argv[1]) if len(sys.argv) > 1 else 1000):
        if p <= 199:
            direct(p, *columns(p, min(30, p - 2)))
            small += p // 2 - 1
        if p > 11 and not test(p, 8) and not test(p, min(32, p - 2)):
            bad.append(p)
        if p >= 13 and not stronger(p, 10) and not stronger(p, 32):
            extra.append(p)
        count += p // 2 - 1
    print(
        "direct",
        small,
        "columns",
        count,
        "undecided above 11",
        bad,
        "stronger undecided",
        extra,
    )
