"""Test the derivative equations on individual geometric permutation orbits."""

from derivative import (
    N,
    M,
    setup,
    inputs,
    constants,
    exceptional,
    wild,
    orbit_blocks,
    scalar,
    inv,
)
from flint import fmpz


def vectors(p, m, h):
    x = N([0, 1], p)
    zero = N([], p)
    A = [zero, N([0] + [inv(i, p) for i in range(1, p)], p)]
    Z = [zero, zero]
    for n in range(1, m):
        t, r = divmod(A[n], x * (1 - x))
        u, s = divmod(Z[n], x * (1 - x))
        assert not r and not s
        A.append(-(x * t).integral())
        Z.append((t - x * u).integral())
    v = x.xgcd(h)[1].pow_mod(p, h)
    assert v * (x**p) % h == 1
    B = [zero] * (m + 1)
    Q = [zero] * (m + 1)
    b = [(-i * scalar(p, i)) % p if i >= 3 and i % 2 else 0 for i in range(m + 1)]
    for n in range(3, m + 1):
        c = b[n] * inv(b[3], p) % p
        cp = (
            sum(b[i] * b[n - i] for i in range(3, n - 2)) * inv(2 * b[3], p) % p
            if n % 2 == 0
            else 0
        )
        B[n] = (c * A[3] - A[n]) * v % h
        if n % 2 == 0:
            Q[n] = (B[n] - Z[n] + cp * A[3]) * v % h
    return B, Q, b


def test(p):
    m = p // 2 - 3
    assert not exceptional(p) and sum(wild(p, r) for r in range(1, p - 1)) >= m - 1
    blocks = orbit_blocks(p)
    x = N([0, 1], p)
    h = 1 + 0 * x
    for f, mult in blocks:
        h *= f
    ell = N([0] + [inv(i, p) for i in range(1, p)], p)
    std = x * (1 - x) * (x * x - x + 1)
    assert not ell % h and h.gcd(std).degree() == 0
    assert any(mult == 1 for _, mult in blocks)
    complete = x * (1 - x) * (x * x - x + 1) ** (1 if p % 6 == 5 else 2)
    for f, mult in blocks:
        assert mult in (1, 2)
        complete *= f**mult
    assert complete == ell
    assert h.gcd(h.derivative()).degree() == 0
    assert h.gcd((2 * x - 1) * (x + 1) * (x - 2)).degree() == 0
    assert h.degree() % 6 == 0
    d = h.degree() // 6
    B, Q, b = vectors(p, m, h)
    scale, syms, q, factor = setup(p, [])
    extra = inputs(p, extra=True)
    L = []
    v = x.xgcd(h)[1] % h

    assert not h.compose_mod(v, h) and not h(1 - x) % h

    def trace(f):
        rev = f.reverse(degree=f.degree())
        return f.degree() - x * rev.derivative() * rev.inverse_series_trunc(6 * d)

    weights = sum(mult * trace(f) for f, mult in blocks)

    def symm(F):
        V = F + F(1 - x)
        return (V + V.compose_mod(v, h) + V.compose_mod(v(1 - x), h)) % h

    for n in range(8, m + 1, 2):
        D = constants(p, n, syms, extra)
        V = symm(Q[n] - sum(b[j] * D[j] * B[n - j] for j in range(3, n - 2, 2)))
        assert sum(int(weights[i]) * int(V[i]) for i in range(6 * d)) % p == 0
        L.append([int(V[i]) for i in range(6 * d)])
    rank = M(L, p).rank()
    assert rank == d - 1
    print(
        "geometric",
        p,
        d,
        len(L),
        rank,
        "gap",
        d - 1 - rank,
        "early",
        d - 1 - M(L[: d - 1], p).rank() if d > 1 else 0,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    tested = 0
    for p in range(47, 235, 2):
        if fmpz(p).is_prime() and not exceptional(p):
            test(p)
            tested += 1
    assert tested == 29
