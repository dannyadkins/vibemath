"""Multiplicative constraints for two missing indices."""

from math import comb, factorial, gcd, prod
from random import Random

from flint import fmpq as Q
from flint import fmpq_poly as R
from flint import fmpz
from flint import fmpz_poly as Z

from irregular_index import difference, upper

X = R([0, 1])


def make(a, N=70):
    # f_i=A_i(x)+c B_i(x)+d C_i(x)
    F = {1: [X**0, X * 0, X * 0], 2: [X, X * 0, X * 0]}
    H = Q(1)
    for n in range(4, N + 1, 2):
        H += Q(1, n - 2) + Q(1, n - 1)
        F[n] = [X * v for v in F[n // 2]]
        L = difference(a, n - 1)
        Y = upper(a, n - 1)
        rhs = [
            (2 - 2 * X) * H,
            R([-Q(L.numerator, L.denominator)]),
            R([Q(Y.numerator, Y.denominator)]),
        ]
        F[n - 1] = [
            (
                rhs[j]
                + 2 * F[n][j]
                - sum((-1) ** (i - 1) * comb(n, i) * F[i][j] for i in range(1, n - 1))
            )
            / n
            for j in range(3)
        ]
        for u in range(3, n, 2):
            if u * u > n - 1:
                break
            if (n - 1) % u:
                continue
            v = (n - 1) // u
            A, B, C = F[u]
            U, V, W = F[v]
            terms = [A * U, A * V + B * U, A * W + C * U, B * V, B * W + C * V, C * W]
            for j in range(3):
                terms[j] -= F[n - 1][j]
            yield n, u, terms


def determinant(rows):
    A = [r[:] for r in rows]
    sign = 1
    d = R([1])
    for j in range(len(A) - 1):
        z = next((i for i in range(j, len(A)) if A[i][j]), None)
        if z is None:
            return X * 0
        if z != j:
            A[z], A[j] = A[j], A[z]
            sign = -sign
        for i in range(j + 1, len(A)):
            for k in range(j + 1, len(A)):
                A[i][k], b = divmod(A[i][k] * A[j][j] - A[i][j] * A[j][k], d)
                assert not b
        d = A[j][j]
    return sign * A[-1][-1]


def reduce_gcd(m, polys):
    if m == 1:
        return 1

    def P(h):
        return Z([x % m for x in h])

    A = P([])
    for h in polys:
        B = P(h)
        while B:
            d = fmpz(int(B.leading_coefficient())).gcd(m)
            if d != 1:
                u = m
                while (e := u.gcd(d)) > 1:
                    u //= e
                return reduce_gcd(d, polys) * reduce_gcd(u, polys)
            while A.degree() >= B.degree():
                A = P(
                    A * B.leading_coefficient()
                    - B.left_shift(A.degree() - B.degree()) * A.leading_coefficient()
                )
            A, B = B, A
        if A.degree() == 0 and fmpz(int(A[0])).gcd(m) == 1:
            return 1
    return m


def check(a, N=80):
    raw = [r for n, u, r in make(a, N)]
    cols = [i for i in range(6) if any(r[i] for r in raw)]
    expected = (
        list(range(6))
        if a <= 7
        else list(range(5))
        if a <= 13
        else list(range(4))
        if a <= 35
        else [0, 1, 3]
    )
    assert cols == expected
    rows = [[r[j] for j in cols] for r in raw]
    h = (X - 1) * (2 * X - 1) * (2**a * X - 1)
    ff = []
    rng = Random(a)
    g = fmpz(0)
    for attempt in range(80):
        mat = rng.sample(rows, len(cols))
        d = determinant(mat)
        assert not d % h
        if not d:
            continue
        f = (d // h).numer()
        if not g and ff or g and len(ff) == 2:
            g = g.gcd(ff[0].resultant(f))
        ff.append(f)
        if g and len(ff) >= 3:
            while (l := g.gcd(factorial(2048))) > 1:
                g //= l
            g = fmpz(reduce_gcd(g, ff))
            if g == 1:
                break
    print(
        a,
        N,
        cols,
        len(ff),
        g.bit_length(),
        g if g.bit_length() < 120 else "",
        flush=True,
    )
    assert g == 1, (a, N, g)
    return len(ff)


def tail(a):
    D = []
    G = 0
    e = [1] + [0] * 10
    for l in range(1, a + 11):
        for i in range(10, 0, -1):
            e[i] += l * e[i - 1]
        if l < a or l % 2 == 0:
            continue
        D.append(
            e[l - a]
            - sum(
                prod(range(k + 2, l + 1)) * comb(l + 1, k) * D[j]
                for j, k in enumerate(range(a, l, 2))
            )
        )
        if not fmpz(l).is_prime():
            G = gcd(G, D[-1])
            while G and (u := gcd(G, factorial(2048))) > 1:
                G //= u
            if G == 1:
                return l - a
    raise ValueError(a)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError
    count = 0
    for a in range(3, 512, 2):
        count += check(a, 80 if a < 15 else 2 * a + 6 if a < 37 else 36)
    print(
        "total",
        count,
        "maximum composite offset",
        max(tail(a) for a in range(37, 512, 2)),
    )
