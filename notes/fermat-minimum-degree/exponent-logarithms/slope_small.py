"""Integer identities for the first slope determinants."""

from math import factorial, comb, prod, gcd
from flint import fmpz, fmpq_poly, nmod_poly
from flint import fmpq_mpoly_ctx, fmpq as Q


def small(K):
    S = fmpq_mpoly_ctx.get(tuple("Xabcdefghij"[: 1 + comb(K, 2)]))
    X, *h = S.gens()
    den = prod(X + j for j in range(3, 2 * K + 1))
    W = prod(
        (X + j) ** ((j - 1) // 2 * (K - (j - 1) // 2)) for j in range(3, 2 * K + 1)
    )

    def upper(i, j):
        k = 2 * (j - i)
        return (
            prod(X + l for l in range(2 * i + 1, 2 * j + 1)) * Q(1, factorial(k)) - 1
        ) * (Q.bernoulli(k) / k)

    def op(i, j):
        if i > j:
            return h[comb(i - 1, 2) + j - 1] * den
        if i == j:
            return sum((den // (X + l) for l in range(3, 2 * i + 1)), X * 0)
        return upper(i, j) * den

    A = [[op(i, j) for j in range(1, K + 1)] for i in range(1, K + 1)]
    r = [upper(0, j) for j in range(1, K + 1)]
    M = [r]
    for _ in range(K - 1):
        M.append([sum(a * b for a, b in zip(col, M[-1])) for col in zip(*A)])

    def det(B):
        if len(B) == 1:
            return B[0][0]
        return sum(
            (-1) ** i * t * det([r[:i] + r[i + 1 :] for r in B[1:]])
            for i, t in enumerate(B[0])
        )

    f, t = divmod(W * det(M), den ** comb(K, 2) * X**K * (X + 2 * K + 1))
    assert not t
    return S, f


LIMIT = 27


def controlled(n):
    v = abs(int(n))
    assert v
    for a in range(2, LIMIT + 1):
        while v % a == 0:
            v //= a
    assert v == 1, v


def unit(q):
    controlled(q.numerator)
    controlled(q.denominator)


def coeffs(S, z):
    data = [{} for _ in range(z.degrees()[0] + 1)]
    for (j, *e), v in z.to_dict().items():
        controlled(v.denominator)
        data[j][(0, *e)] = v
    return [S.from_dict(a) for a in data]


def same(z, h):
    t, r = divmod(z, h)
    assert not r and t.is_constant()
    val = next(iter(t.to_dict().values()))
    unit(val)
    return val


def first(g, i):
    t = g.context().gens()[i]
    return g // t ** min(e[i] for e in g.to_dict())


def uni(g, i):
    L = [0] * (g.degrees()[i] + 1)
    for e, v in g.to_dict().items():
        assert sum(e) == e[i]
        L[e[i]] = v
    val = fmpq_poly(L)
    controlled(val.denom())
    return val.numer()


def common(L):
    result = 0
    for i, w in enumerate(L):
        for v in L[:i]:
            result = gcd(result, int(w.resultant(v)))
    return result


def mod(g, p):
    return nmod_poly([int(z) % p for z in g], p)


def three():
    S, z = small(3)
    X, a, b, c = S.gens()
    F = coeffs(S, z)
    same(F[24], b**2)
    same(F[22].compose(X, a, X * 0, c), a * c**2)
    same(F[20].compose(X, a, X * 0, X * 0), a**2)


def four():
    S, z = small(4)
    X, a, b, c, d, e, f = S.gens()
    O = X * 0
    F = coeffs(S, z)
    same(F[55], d**2 * (b * e - c * d))
    g = F[52] - 270 * F[53]
    _, r = divmod(g, b * e - c * d)
    same(r, d**3)

    def at(pol, B=b, C=c, E=e, F=f, A=a):
        return pol.compose(X, A, B, C, O, E, F)

    # d=e=0
    r1 = at(F[49], E=O)
    r2 = at(F[48], E=O)
    same(r1, b * b * f * (2320 * b + 15309 * f * f))
    same(r2, b * b * f * (46400 * b + 321489 * f * f))
    controlled(321489 - 20 * 15309)
    same(at(F[46], B=O, E=O), a * c * c * f**3)
    same(at(F[43], B=O, C=O, E=O), a * f * (5 * a - 9 * f) ** 2)
    pol = [
        uni(first(at(F[i], B=O, C=O, E=O, F=Q(5, 9) * a), 1), 1) for i in [41, 40, 39]
    ]
    controlled(common(pol))
    # d=0 and e nonzero
    q50 = at(F[50])
    q51 = at(F[51])
    same(q50 - 263 * q51, b * e * (116 * b - 315 * e) * (116 * b + 945 * e))
    same(at(q51, B=O), a**2 * e**3)
    r = -Q(945, 116)
    same(at(q51, B=r * e), e**3 * (a + r * f) ** 2)
    same(at(F[49], B=r * e, F=-a / r), e**4)
    r = Q(315, 116)
    same(at(q51, B=r * e), e**3 * (122500 * e + 2523 * (a + r * f) ** 2))
    # f is now the new variable t=a+315*f_old/116.
    E = -Q(2523, 122500) * f**2
    T = {
        i: first(at(F[i], B=r * E, C=c * f, E=E, F=(1 - a) * f / r, A=a * f), 6)
        for i in range(44, 50)
    }
    P, R = T[49], T[48]
    s = P.derivative("f")
    same(s, O + 1)
    U = P * R.derivative("f") - R * s
    D = U.derivative("c")
    H = D * c - U
    V = -(P.derivative("c") * H + D * (P - s * f - P.derivative("c") * c)) / s
    dd, hh = uni(D, 1), uni(H, 1)
    uni(V, 1)
    L = []
    for j in range(44, 48):
        G = T[j]
        deg = max(y[3] + y[6] for y in G.to_dict())
        pol = sum(
            z * a ** y[1] * D ** (deg - y[3] - y[6]) * H ** y[3] * V ** y[6]
            for y, z in G.to_dict().items()
        )
        L.append(uni(pol, 1))
    g = common(L)
    h = int(dd.resultant(hh))
    print(fmpz(g).factor(), fmpz(h).factor(), flush=True)
    assert g and h
    exceptions = [1871, 12373, 265079]
    for prime in exceptions:
        while g % prime == 0:
            g //= prime
        while h % prime == 0:
            h //= prime
        u = mod(L[0], prime)
        for v in L[1:]:
            u = u.gcd(mod(v, prime))
        print(prime, u, flush=True)
        for alpha, _ in u.roots():
            alpha = int(alpha)
            if int(mod(dd, prime)(alpha)):
                raise ValueError((prime, alpha))
            assert not int(mod(hh, prime)(alpha))
            replace = lambda t: t.compose(X, O + alpha, b, c, d, e, f)
            J = replace(-(P - s * f) / s)
            uni(J, 3)
            res = None
            for j in range(44, 48):
                B0 = replace(T[j]).compose(X, a, b, c, d, e, J)
                y = mod(uni(B0, 3), prime)
                res = y if res is None else res.gcd(y)
            print("remaining", prime, alpha, res, flush=True)
            assert not res.roots()
    controlled(g)
    controlled(h)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    three()
    LIMIT = 59
    four()
    print("ok")
