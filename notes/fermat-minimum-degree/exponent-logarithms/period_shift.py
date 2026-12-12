"""Check the harmonic determinant proof of symmetry using small fields."""

from math import comb, factorial
from flint import fmpz, nmod_mat as M, nmod_poly as N
from irregular_index import upper


def identities(p):
    X = N([0, 1], p)
    P = p - 1
    h = e = X**0
    for m in range(1, p):
        h = h.mul_low((1 - X * pow(m, -1, p)).inverse_series_trunc(P), P)
        for a in range(1, P, 2):
            v = upper(a, m - 1)
            assert e[a] == v.numerator * pow(v.denominator, -1, p) % p
            assert (
                h[a]
                == sum(
                    (-1) ** (j - 1) * comb(m, j) * pow(j, -a, p)
                    for j in range(1, m + 1)
                )
                % p
            )
            if m > P - a:
                assert h[a] == 0
        e *= 1 + X * pow(m, -1, p)
    return P * (P // 2)


def shifted(p, J, B, test):
    """Calculate the determinant and clear all denominators over F_p[X]."""
    X = N([0, 1], p)
    Mx = 2 * J + 1
    # Column C is a linear combination of inverse and polynomial powers.
    coeffs = [(i, (i * i + 2) % p) for i in range(-J, -1, 2)] + [(B, 1)]
    assert J >= 3 and J % 2 == 1 and B >= 1

    def polypair(Y):
        return sum((a * Y ** (J + i) for i, a in coeffs), X * 0), Y**J

    def plus(u, v):
        a, b = u
        c, d = v
        return simp(a * d + c * b, b * d)

    def prod(u, v):
        a, b = u
        c, d = v
        return simp(a * c, b * d)

    def simp(a, b):
        g = a.gcd(b)
        return a // g, b // g

    def neg(u):
        return -u[0], u[1]

    def inv(u):
        assert u[0]
        return u[1], u[0]

    unit = (X**0, X**0)
    zero = (X * 0, X**0)
    H = [unit] + [zero] * J
    E = H.copy()
    rows = []
    for r in range(Mx + 1):
        rows.append(H + E[1:] + [polypair(X + r)])
        H = H.copy()
        E = E.copy()
        for i in range(1, J + 1):
            H[i] = plus(H[i], prod(H[i - 1], (unit[0], X + r + 1)))
        for i in range(J, 0, -1):
            E[i] = plus(E[i], prod(E[i - 1], (unit[0], X + r)))
    raw = [r[:] for r in rows]
    det = unit
    for i in range(Mx + 1):
        j = next(h for h in range(i, Mx + 1) if rows[h][i][0])
        if j != i:
            rows[i], rows[j] = rows[j], rows[i]
            det = neg(det)
        det = prod(det, rows[i][i])
        for j in range(i + 1, Mx + 1):
            scale = prod(neg(rows[j][i]), inv(rows[i][i]))
            for l in range(i, Mx + 1):
                rows[j][l] = plus(rows[j][l], prod(scale, rows[i][l]))
    D = unit[0]
    for r in range(Mx + 1):
        D *= (X + r) ** (J + min(r, J) + min(Mx - r, J))
    assert D.degree() == 5 * J * (J + 1)
    a, b = det
    assert a and not D % b
    Q = (D // b) * a
    assert Q.degree() <= B + 3 * J * J + J - 1
    for x in range(1, p - Mx):
        R = M(
            [[int(a(x)) * pow(int(b(x)), -1, p) % p for a, b in row] for row in raw], p
        )
        assert R.det() * D(x) == Q(x)
    # Test the period translation modulo T^(J+1) in the rational function field.
    if test:
        H = [unit] + [zero] * J
        E = H.copy()
        for r in range(p):
            for i in range(1, J + 1):
                H[i] = plus(H[i], prod(H[i - 1], (unit[0], X + r + 1)))
            for i in range(J, 0, -1):
                E[i] = plus(E[i], prod(E[i - 1], (unit[0], X + r)))
        A = X**p - X
        for i in range(1, J + 1):
            a, b = H[i]
            assert a * A**i == (-1) ** i * b
            a, b = E[i]
            assert a * A == (-b if i == 1 else 0)
    return Q.degree(), D.degree()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(
        sum(identities(p) for p in range(11, 80, 2) if fmpz(p).is_prime()),
        "harmonic pairs",
        flush=True,
    )
    for J in (3, 5, 7, 9):
        for p in (23, 41, 79):
            if 2 * J + 2 >= p:
                continue
            print(p, J, shifted(p, J, 5, p == 23), flush=True)
