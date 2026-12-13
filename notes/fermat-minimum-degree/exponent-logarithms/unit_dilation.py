"""Polynomial checks for dilation of the unit indices and a rank certificate."""

from math import gcd
from flint import nmod_poly as Poly, nmod_mat as Matrix
from sparse_units import primes


def data(p):
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    h = 0
    v = [0]
    for a in range(1, p):
        h += inv[a]
        v.append((inv[2] * inv[a] - h) % p)
    return Poly(inv, p), v


def column(p, v, a):
    r = pow(a, -1, p)
    return Poly([v[i * r % p] for i in range(p)], p)


def dilation(p, n):
    x = Poly([0, 1], p)
    ell, v = data(p)
    # An n-th root branch through (0,1), with the next argument x^n.
    roots = [u for u in range(1, p) if pow(u, n, p) == 1]
    assert len(roots) == n
    inv = pow(n, -1, p)
    u = x**n
    w = ((1 - u) ** inv).truncate(p)
    assert (w**n + u - 1).truncate(p).is_zero()
    assert (ell(u) - sum(ell(x * z) for z in roots)).truncate(p).is_zero()
    wcols = {}

    def expanded(b):
        if b not in wcols:
            # Independent expression for ell(t^n)*J_b(w) on this branch.
            z = pow(w, b, x**p)
            H, rem = divmod(z - 1, u)
            assert not rem
            q = p - n
            L = ell(u) // u
            wcols[b] = (
                b * pow(2, -1, p) * (z + 1) * L * H.inverse_series_trunc(q)
            ).truncate(q)
        return wcols[b]

    count = 0
    for a in range(2, min(p // 2, 13) + 1):
        b = min(n * a % p, (-n * a) % p)
        A = column(p, v, a)
        B = column(p, v, b)
        assert (n * A(u) - sum(B(x * z) for z in roots)).truncate(p).is_zero()
        # Multiply the local formula by t^n, as in (274).
        # Use P_1 directly to avoid clearing the vanishing factor.
        left = n * (column(p, v, 1) - A)(1 - u)
        right = expanded(n) - expanded(b)
        assert (u * (left - right)).truncate(p).is_zero()
        count += 1
    return count


def example():
    p, n = 10009, 2
    idx = [a for a in range(1, p // 2 + 1) if min(n * a % p, -n * a % p) <= 40]
    assert idx == list(range(1, 21)) + list(range(4985, 5005))
    e = sum(gcd(i, j) == 1 for j in range(2, 41) for i in range(1, j))
    assert e == 489 and n * (n + 1) * ((n + 1) * e + n + n * n // 2) == 8826 < p
    # Full defect U(x)+U(1-x), evaluated by direct polynomial substitution.
    ell, v = data(p)
    x = Poly([0, 1], p)
    rows = []
    for a in idx[1:]:
        W = column(p, v, 1) - column(p, v, a)
        U = (W - W[1] * ell) // x
        V = U + U(1 - x)
        rows.append([int(V[i]) for i in range(160)])
    M = Matrix(rows, p)
    assert M.rank() == len(rows) - 1
    print("p", p, "indices", len(idx), "rows", len(rows), "rank", M.rank())


if __name__ == "__main__":
    print(
        "filtered column pairs",
        sum(
            dilation(p, n)
            for p in primes(199)
            for n in range(1, min(8, p // 2) + 1)
            if not (p - 1) % n
        ),
    )
    example()
