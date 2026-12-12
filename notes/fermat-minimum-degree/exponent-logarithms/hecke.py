"""Weighted exterior relations from the Manin matrices of prime determinant."""

from collections import Counter
from functools import cache
from math import comb, gcd
from flint import fmpz, fmpz_mat, fmpq


@cache
def matrices(q):
    # a > b >= 0, e > c >= 0. The adjugates with positive off-diagonal
    # entries have the column inequalities of the Manin set.
    assert fmpz(q).is_prime()
    L = []
    for a in range(1, q + 1):
        for c in range(q):
            for b in range(a):
                e, r = divmod(q + b * c, a)
                if r == 0 and e > c:
                    L.append((a, b, c, e))
    left = Counter((a, c) for a, b, c, e in L if c)
    right = Counter((b, e) for a, b, c, e in L if b)
    assert left == right
    assert all(v == 1 and gcd(*u) == 1 for u, v in left.items())
    for a, b, c, e in L:
        if c:
            n = (e + c - 1) // c
            assert (n * a - b, a, n * c - e, c) in L
    return tuple(L)


def indices(d):
    return range(2, d // 2, 2)


def powers(d, u, v):
    return [
        [comb(i, j) * u**j * v ** (i - j) for j in range(i + 1)] for i in range(d + 1)
    ]


def op(d, q):
    # Unscaled coefficient of the indicated even power of x, after
    # substituting into x^i y^(d-i) - x^(d-i) y^i.
    L = indices(d)
    M = [[0] * len(L) for z in L]
    ops = matrices(q)
    for a, b, c, e in ops:
        X, Y = powers(d, e, b), powers(d, c, a)
        for j, i in enumerate(L):
            # Compute just one monomial. The sum over the matrices is
            # symmetric in the two coordinates.
            s = X[i]
            t = Y[d - i]
            ss = [(l, u) for l, u in enumerate(s) if u]
            if not c:
                tt = [(l, u) for l, u in enumerate(t) if u]
                prod = lambda z: sum(s[z - l] * v for l, v in tt if 0 <= z - l <= i)
            else:
                prod = lambda z: sum(u * t[z - l] for l, u in ss if 0 <= z - l <= d - i)
            for k, z in enumerate(L):
                M[k][j] += prod(z) - prod(d - z)
    for i in range(len(L)):
        M[i][i] -= 1 + q ** (d + 1)
    return M


def manin(d):
    L = indices(d)
    return [
        [
            comb(i, z) - comb(i, d - z) - comb(d - i, z) + comb(d - i, d - z) - (i == z)
            for i in L
        ]
        for z in L
    ]


def strip(n, d):
    for i in range(2, d + 5):
        while n % i == 0:
            n //= i
    return n


def reduce(d, A):
    r = len(indices(d))
    H = fmpz_mat(A).hnf().tolist()[:r]
    det = 1
    for i in range(r):
        det *= H[i][i]
    return H, strip(det, d) if det else 0


def check(d, limit=37):
    B = strip(int(abs(fmpq.bernoulli(d + 2).numerator)), d)
    F = manin(d)
    rr = len(F) - fmpz_mat(F).rank()

    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if q > limit:
            break
        F, t = reduce(d, F + op(d, q))
        assert t and t % B == 0, (d, q, t, B)
        if q == 2:
            at2 = t // B
        if q == 3:
            at3 = t // B
        if q >= 3 and t == B:
            return d + 2, rr, at2, at3, q
    raise RuntimeError((d, q, B, t))


def direct(p, d, q):
    """Sum the actual weighted unit coordinates, including all low pairs."""
    P = p - 1
    assert d <= P - 4 and 1 < q < p
    rows = op(d, q)
    edges = matrices(q) + ((q, 0, 0, q), (1, 0, 0, 1))
    factors = [1] * (len(edges) - 2) + [-1, -q]
    L = indices(d)
    calls = 0
    for i in range(2, P, 2):
        j = (-d - i) % P
        # At the valuation index use the constant coordinate of D.
        if i >= j and j:
            continue
        values = []
        for h in range(1, p):
            v = 0
            for (a, b, c, e), s in zip(edges, factors, strict=True):
                x, y = (a * h + c) % p, (b * h + e) % p
                if x * y:
                    v += s * (pow(x, i, p) * pow(y, j, p) - pow(x, j, p) * pow(y, i, p))
            values.append(v % p)
        for k, z in enumerate(L):
            actual = -sum(pow(h, z, p) * v for h, v in enumerate(values, 1)) % p
            ref = 0
            if i + j > P:
                # i=P-b, j=P-a with a<b; reverse the wedge.
                a = P - j
                ref = (
                    -rows[k][L.index(a)]
                    * comb(d, a)
                    * pow(comb(d, z), -1, p)
                    * pow(q, -d, p)
                    % p
                )
            assert actual == ref, (p, d, q, i, j, z, actual, ref)
            calls += 1
    return calls


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tests = sum(
        direct(p, d, q)
        for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
        for d in range(6, p - 4, 2)
        for q in [2, 3, 5, 7]
        if q < p
    )
    print("direct", tests, flush=True)
    for d in range(6, 164, 2):
        k, r, t, u, v = check(d)
        print(k, r, len(str(t)), u, v, flush=True)
