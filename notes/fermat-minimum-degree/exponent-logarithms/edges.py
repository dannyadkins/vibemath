"""Extreme cusp-cleared coefficients for the t=-3 moment."""

from flint import fmpq_poly as R, fmpq as Q, fmpz_mat as Mat, fmpz
from math import factorial, lcm, prod, gcd
from random import Random
from flint import fmpq_mpoly_ctx as C, nmod_mat
from functools import lru_cache


@lru_cache(8)
def columns(d):
    n = 2 * d + 2
    X = R([0, 1])
    z = X / 3
    for _ in range(d):
        z = (1 - z**3).truncate(n).integral() / 3
    G = z.integral()
    M = []
    for j in range(d):
        e = d - j
        col = []
        for l in range(2 * d):
            k = d + j - l
            c = Q(0)
            if 0 < k <= e:
                c = factorial(e + k) * (G**k)[e + k] / factorial(k)
            col.append(c)
        assert col[2 * j]
        assert all(not v for v in col[: 2 * j])
        M.append([x / col[2 * j] for x in col])
    assert M[0][3] == Q(-(d - 2) * (d - 3), 5 * (2 * d - 1))
    return M


T = C.get(["x", "y"])
x, y = T.gens()


def system(d, q, depth, nvar):
    M = q - 4 * d - 3
    rows = []
    for side in (1, -1):
        u, v = (
            (x, y)
            if nvar == 2
            else ((3 - M) / Q(2) + x, (3 - M) / Q(2) - x)
            if nvar == 1
            else (M - 3, M - 3)
        )
        power = [M, u, v] if side == 1 else [M, v, u]
        coeff = [T.constant(1)]
        for k in range(1, 2 * d):
            coeff.append(sum(power[i % 3] * coeff[k - i] for i in range(1, k + 1)) / k)
        A = [
            [coeff[k - j] if k >= j else T.constant(0) for j in range(q + 1)]
            for k in range(2 * d)
        ]
        for j, col in enumerate(columns(d)):
            for l in range(2 * j + 1, 2 * d):
                if col[l]:
                    A[l] = [u - col[l] * v for u, v in zip(A[l], A[2 * j], strict=True)]
        for l in range(1, 2 * d, 2):
            row = A[l] if side == 1 else A[l][::-1]
            R = {
                (i, j, k): c
                for k, z in enumerate(row)
                for (i, j), c in z.to_dict().items()
            }
            den = lcm(*(int(c.denominator) for c in R.values()))
            w = (l if side == 1 else q - l) % 3
            if nvar == 2:
                assert all((i - j + k) % 3 == w for i, j, k in R)
            if nvar == 0:
                rows.append({key: int(den * c) for key, c in R.items()})
                continue
            for a in range(depth - l + 1):
                for b in range(depth - l - a + 1):
                    if (nvar == 2 and (a - b + w) % 3) or (nvar == 1 and b > 0):
                        continue
                    rows.append(
                        {(i + a, j + b, k): int(den * c) for (i, j, k), c in R.items()}
                    )
    keys = sorted(
        {key for r in rows for key in r}, key=lambda t: (sum(t[:2]), t), reverse=True
    )
    assert keys[-1] == (0, 0, 0)
    return [[r.get(k, 0) for k in keys] for r in rows]


def pivots(A):
    E, r = nmod_mat(A, 1000003).rref()
    return [next(i for i, t in enumerate(row) if t) for row in E.tolist()[:r]]


def solve(A):
    rng = Random(1)
    target = [0] * (len(A[0]) - 1) + [1]
    denom = 0
    for i in range(6):
        if i == 1:
            A.reverse()
        elif i > 1:
            rng.shuffle(A)
        At = list(map(list, zip(*A)))
        J = pivots(At)
        B = [[r[j] for j in J] for r in At]
        I = pivots(list(map(list, zip(*B))))
        if len(I) != len(B) and len(B) - 1 not in I:
            return False
        C = Mat([B[k] for k in I])
        X = C.solve(Mat([[target[k]] for k in I]))
        w = lcm(*(int(r.denominator) for r in X.entries()))
        vect = Mat([[int(r * w)] for r in X.entries()])
        if Mat(B) * vect != Mat([[w * t] for t in target]):
            return False
        denom = gcd(denom, w)
        for j in range(2, 54):
            while denom % j == 0:
                denom //= j

        if denom == 1:
            return True
    return False


def check(d, q):
    nvar = 2 if q <= 2 * d - 17 else 1 if q <= 2 * d - 14 else 0
    start = 2 * q + 5 if nvar == 2 else 2 * q + 2 if nvar == 1 else 0
    for D in range(start, start + 5 if nvar else 1):
        A = system(d, q, D, nvar)
        print("d,q,nvar,D,rows,cols", d, q, nvar, D, len(A), len(A[0]), flush=True)
        if solve(A):
            return True
    return False


def ratio(d, j):
    """Coefficient at offset 3j from the leading term of the column at e=d."""
    V = R([0, 1])
    z = V / 3
    for _ in range(5):
        z = (1 - z**3).truncate(12).integral() / 3
    H = (6 * z.integral()).right_shift(2) - 1

    def falling(u, m):
        return prod(u - i for i in range(m))

    k = 3 * j
    a = (
        6**k
        * falling(d, k)
        * sum(falling(d - k, i) * (H**i)[k] / factorial(i) for i in range(1, j + 1))
    )
    b = falling(2 * d, k)
    g = a.gcd(b)
    return a // g, b // g


def odd(d, f, k):
    if k < 9:
        A, B = ratio(d - (k - 3) // 2, 1)
        return f[k] * B - f[k - 3] * A
    assert k == 9
    A, B = ratio(d, 2)
    C, E = ratio(d, 3)
    L, N = ratio(d - 3, 1)
    return (f[9] * E - C) * B * N - (f[6] * B - A) * L * E


def small():
    # Equal or adjusted-equal multiplicities. In all cases p >= 4*d+4.
    d = R([0, 1])
    m = -(4 * d + 3) / 3
    f = {0: d**0, 3: m, 6: m * (m + 1) / 2, 9: m * (m + 1) * (m + 2) / 6}
    a, b = odd(d, f, 3), odd(d, f, 9)
    z = a.resultant(b)
    exceptional = []
    for p, _ in z.numerator.factor():
        if p % 6 == 5 and p >= 29:
            exceptional.append(int(p))
            assert all(
                a(i).numerator % p or b(i).numerator % p
                for i in range(6, (int(p) - 4) // 4 + 1)
            )
    assert sorted(exceptional) == [113, 149, 239, 677]
    print("equal exponents, resultant numerator", z.numerator.factor())

    # Palindromic quadratic after a rotation, s not -1 or 2.
    d, s = x, y
    powers = [-4 * d - 1, s, s]
    f = [T.constant(1)]
    for j in range(1, 10):
        f.append(sum(powers[i % 3] * f[j - i] for i in range(1, j + 1)) / j)
    for j in range(9, 0, -1):
        f[j] = f[j] - s * f[j - 1] + (f[j - 2] if j >= 2 else 0)
    U = [odd(d, f, k) for k in (3, 5, 7, 9)]
    for j in (1, 2):
        divisor = (s - 2) * (s + 1)
        assert U[j] % divisor == 0
        U[j] = U[j] // divisor
    W = []
    for v in U[1:]:
        h = R([])
        for (i, j), c in U[0].resultant(v, "y").to_dict().items():
            assert j == 0
            h[i] = c
        W.append(h.numer())
    g = fmpz(gcd(W[0].resultant(W[1]), W[0].resultant(W[2])))
    assert g == 2**273 * 3**24 * 5**47 * 13**2 * 23 * 37**15
    print("palindromic quadratic, gcd", g.factor())


if __name__ == "__main__":
    small()
    for d in range(6, 15):
        for q in range(2, 2 * d - 10):
            assert check(d, q), (d, q)
    print("passed")
