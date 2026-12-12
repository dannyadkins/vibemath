"""Multiplicative rank-two sequences fixed by the signed binomial transform."""

from math import comb, gcd
from flint import fmpq, fmpq_mpoly_ctx


def polynomials(bound):
    C = fmpq_mpoly_ctx.get(("t", "z", "w"))
    t, z, w = C.gens()
    O, I = C.constant(0), C.constant(1)
    D = {1: O, 2: O, 3: I / 2, 4: I}
    E = {1: O, 2: I, 3: w}

    def by4(k):
        return D[2 * k] + 1 + z * D[k] + (1 + t) * E[k]

    def by3(k):
        return I / 2 + (1 + z / 2) * D[k] + w * E[k]

    def set_even(i, v):
        D[i] = v
        k = i // 2
        E[k] = v - D[k]

    def step(n, start):
        return sum((-1) ** (i + 1) * comb(n, i) * D[i] for i in range(1, start))

    n = 6
    while n <= bound:
        if n % 12 == 2:
            # n-1 and n are unknown. Solve the two equations at n, n+2.
            if n + 2 > bound:
                break
            a = step(n, n - 1)
            m = n + 2
            c = by3((n + 1) // 3)
            b = by4(m // 4)
            h = step(m, n - 1) + m * c - 2 * b
            value = (h - comb(m, 3) * a / n) / (comb(m, 2) - fmpq(2 * comb(m, 3), n))
            set_even(n, value)
            D[n - 1] = (2 * value - a) / n
            D[n + 1] = c
            set_even(m, b)
            n += 4
            continue
        a = step(n, n - 1)
        if n % 12 == 10:
            D[n - 1] = by3((n - 1) // 3)
            set_even(n, (a + n * D[n - 1]) / 2)
        else:
            assert n % 12 in (0, 6, 8)
            if n % 4 == 0:
                k = n // 4
                v = by4(k)
            else:
                v = by3(n // 3)
            set_even(n, v)
            D[n - 1] = (2 * v - a) / n
        n += 2

    assert max(D) == bound
    assert all(step(n, n + 1) == D[n] for n in range(2, bound + 1, 2))
    assert all(by4(i) == D[4 * i] for i in range(1, bound // 4 + 1))
    assert all(by3(i) == D[3 * i] for i in range(1, bound // 3 + 1))
    assert all(D[2 * i] - D[i] == E[i] for i in range(1, bound // 2 + 1))
    out = []
    for i in range(5, bound + 1):
        if gcd(i, 6) > 1:
            continue
        for j in range(i, bound // i + 1):
            if gcd(j, 6) > 1 or i * j not in D:
                continue
            P = D[i * j] - D[i] - D[j] - z * D[i] * D[j] - E[i] * E[j]
            out.append((i * j, i, j, P))
            if i * j in E:
                Q = (
                    E[i * j]
                    - E[i]
                    - E[j]
                    - z * (D[i] * E[j] + D[j] * E[i])
                    - t * E[i] * E[j]
                )
                out.append((2 * i * j, i, j, Q))
    return D, E, sorted(out, key=lambda r: r[:3])


def weight(m):
    return m[0] + 2 * m[1] + m[2]


def integer_system(F, bound):
    from math import lcm

    rows = []
    for n, _, _, f in F:
        d = bound - max(map(weight, f.monoms()))
        if d < 0:
            continue
        den = lcm(*(int(v.denominator) for v in f.coeffs()))
        poly = {m: int(v * den) for m, v in f.terms()}
        for i in range(d + 1):
            for j in range((d - i) // 2 + 1):
                for k in range(d - i - 2 * j + 1):
                    rows.append(
                        {(u + i, v + j, w + k): a for (u, v, w), a in poly.items()}
                    )
    monoms = sorted(set().union(*rows), key=lambda x: (weight(x), x), reverse=True)
    a = [[r.get(k, 0) for k in monoms] for r in rows]
    target = {(0, 0, 0): 1, (1, 0, 0): 1, (0, 1, 0): -1}
    assert set(target) <= set(monoms)
    v = [target.get(k, 0) for k in monoms]
    return a, v


def pivots(rows):
    from flint import nmod_mat

    rr, rk = nmod_mat(rows, 65537).rref()
    idx = []
    j = 0
    for i in range(rk):
        while not rr[i, j]:
            j += 1
        idx.append(j)
        j += 1
    return idx


def certify(F, d):
    from flint import fmpz_mat
    from math import lcm, factorial
    from random import Random

    rng = Random(1)
    a, v = integer_system(F, d)
    print("system", len(a), len(v), flush=True)
    common = 0
    for trial in range(5):
        if trial:
            rng.shuffle(a)
        rows = pivots(list(map(list, zip(*a))))
        mat = [a[i] for i in rows]
        cols = pivots(mat)
        M = fmpz_mat([[r[j] for j in cols] for r in mat]).transpose()
        y = M.solve(fmpz_mat([[v[j]] for j in cols]))
        scale = lcm(*(int(q.denominator) for q in y.entries()))
        vec = fmpz_mat([[int(scale * q) for q in y.entries()]])
        assert vec * fmpz_mat(mat) == fmpz_mat([[scale * i for i in v]])
        common = gcd(common, scale)
        g = gcd(common, factorial(512))
        while g > 1:
            common //= g
            g = gcd(common, g * g)
        print(
            "verified", len(rows), scale.bit_length(), common.bit_length(), flush=True
        )
        if common == 1:
            return True
    if common.bit_length() < 256:
        print(common)
    return False


def tail():
    from flint import fmpq_poly as Q, fmpz, fmpz_poly as Z
    from math import factorial, prod

    A = Q([0, 1])
    D = {}
    for i in range(0, 11, 2):
        # The coefficient of T^i in prod_{h=1}^l (1+h*T)
        # is a polynomial of degree at most 2i in l.
        V = Q()
        z = Q([1])
        for l in range(2 * i + 1):
            if l:
                z *= 1 + l * A
            V += z[i] * prod(
                ((A + i - k) / (l - k) for k in range(2 * i + 1) if k != l),
                start=Q([1]),
            )
        for j, value in D.items():
            r = prod(A + k for k in range(j + 2, i + 1))
            r *= prod(A + k for k in range(j + 1, i + 2))
            V -= value * r / factorial(i - j + 1)
        D[i] = V
    assert D[0] == 1
    assert 24 * D[2] == -prod(A + j for j in range(4))

    def primitive(i, factor):
        g = factor * D[i]
        q, r = divmod(g, prod(A + j for j in range(i + 2)))
        assert r == 0 and all(x.denominator == 1 for x in q.coeffs())
        return Z([int(x) for x in q.coeffs()])

    f = primitive(4, 5760)
    g = primitive(10, -367873228800)
    assert f == Z([62, 43, 7])
    result = f.resultant(g)
    print("tail", result, abs(result).factor())
    assert result == -5871574039768399872
    assert all(q < 2**31 for q, _ in fmpz(abs(result)).factor())


def counts():
    from fractions import Fraction

    small = [2, 3, 5, 7, 11, 13, 17, 19]
    assert sum(Fraction(1, q * q) for q in small) + Fraction(1, 40) < Fraction(47, 100)
    for n in range(31):
        u = sum(gcd(i, 30) == 1 for i in range(1, n + 1))
        assert abs(4 * n - 15 * u) <= 15
    for m in range(22, 100):
        S = [i for i in range(1, 2 * m + 1) if i <= m or gcd(i, 30) > 1]
        assert sum(gcd(x, y) == 1 for x in S for y in S) > (m + 1) ** 2
    print("ratio counts through 99")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    D, E, F = polynomials(168)
    assert certify(F, 8)
    tail()
    counts()
