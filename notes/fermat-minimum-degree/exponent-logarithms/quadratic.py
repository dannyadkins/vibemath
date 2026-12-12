"""Extra real symbols and the tame correction in character (p+1)/2."""

from math import factorial
from flint import nmod_poly as N, nmod_mat as M
from ninth import inv, reg, Epoly
from irregular_four import exceptional
from math import isqrt
from flint import fmpz


def correction(p, q, h, A, B):
    """v_q(A+B*tau)=h at tau=-A/B, tau^2=-p."""
    P = p - 1
    g = p // 2
    m = g + 1
    assert (
        p % 4 == 3
        and pow(q, g, p) == 1
        and (A * A + p * B * B == 4 * q**h)
        and A * B % q != 0
    )
    f = next(t for t in range(1, g + 1) if pow(q, t, p) == 1)
    # Evaluate in one field over q where tau=-A/B.
    w = N([0, 1], q)
    tau = N([0] + [(1 if pow(i, g, p) == 1 else -1) % q for i in range(1, p)], q)
    F = (tau + A * inv(B, q)).gcd(N([1] * p, q))
    assert F.degree() == g
    H = F.factor()[1][0][0]
    assert H.degree() == f
    assert not (tau * B + A) % H
    R = 0 * w + 1
    u = R
    for a in range(1, p):
        u = u * w % H
        R = R * (1 - u).pow_mod((-pow(a, -m, p)) % p, H) % H
    R = R.pow_mod((q**f - 1) // p, H).pow_mod(q * inv(f, p) % p, H)
    digit = next(a for a in range(p) if w.pow_mod(a, H) == R)
    # x=(zeta-1)^q/(zeta^q-1), so (q-omega(q))/p, with the same sign as q^f-1.
    return digit, 2 * digit * B * inv(h * m * A * factorial(g), p) % p


def variable(p):
    g = p // 2
    t = N([0, 1], p)
    E = Epoly(p)
    u = t * 0 + 1
    for _ in range(p.bit_length() + 1):
        z = t * u
        v = (u ** (g - 1)).truncate(p)
        e = E.compose_mod(z, t**p)
        diff = (e - v * u).truncate(p)
        if not diff:
            return z
        u += diff.mul_low(
            (g * v - t * E.derivative().compose_mod(z, t**p)).inverse_series_trunc(p), p
        )
    raise AssertionError


def supplement(p, q, z, corr, negative=False):
    assert q in (5, 7)
    g = p // 2
    d = q // 2
    T = N([0, 1], p)
    w = -(2 + z) if negative else 2 + z
    a = 0 if negative else d
    F = w * w + w - 1 if q == 5 else w**3 + w * w - 2 * w - 1
    assert F == (w - 2) ** d + q * (w - 1) ** (d - 1)
    x = ((w - 2) ** d) // T**a
    v = F.inverse_series_trunc(p)
    y = (1 - x * T**a * v).truncate(p)

    def logs(f, c):
        assert f[0] == c % p
        v = f.derivative().mul_low(f.inverse_series_trunc(p), p)
        return [(-(pow(c, p - 1, p * p) - 1) // p) % p] + [
            int(v[i - 1]) * inv(i, p) % p for i in range(1, p)
        ]

    L = logs(x.mul_low(v, p), 4**d if negative else inv(q, p * p))
    U = logs(y, -q * 3 ** (d - 1) if negative else 1)
    X = {0: a}
    Y = {0: 0}
    for i in range(2, p - 1, 2):
        s = (pow(2, i, p) - 1) if negative else 1
        t = (pow(3, i, p) - 1) * (1 if negative else pow(2, i, p) - 1)
        X[i] = (q - pow(q, i, p)) * s * inv(2, p) % p
        Y[i] = ((d - 1) * t - (pow(q, i, p) - 1) * s) * inv(2, p) % p
    return X, Y, L, U, corr * ((pow(2, g + 1, p) - 1) if negative else 1) % p


CASES = {
    139: [(5, 3, 19, 1), (7, 3, 11, 3)],
    211: [(5, 3, 17, 1)],
    283: [(7, 3, 33, 1)],
}


def supplements(p, args):
    z = variable(p)
    for arg in args:
        _, corr = correction(p, *arg)
        for neg in (False, True):
            yield supplement(p, arg[0], z, corr, neg)


def find(p, q):
    # Return the power h of a quadratic prime above q and a norm witness.
    if pow(q, p // 2, p) != 1:
        return None
    for h in range(1, 17):
        s = 4 * q**h
        for b in range(1, isqrt(s // p) + 1):
            A = isqrt(s - p * b * b)
            if A * A + p * b * b == s and A * b % q:
                return q, h, A, b
    return None


def verify(p):
    from lifted import families, equations

    g = p // 2
    P = p - 1
    args = [a for q in (5, 7) if (a := find(p, q))]
    if not args:
        return (0, 0)
    if p in CASES:
        assert args == CASES[p]
    n = m = g + 1
    j = m // 2
    t = g + j
    assert g - 1 not in exceptional(p)
    syms, _ = families(p, exceptional(p))
    cols = [(a, (m - a) % P) for a in range(0, P, 2) if a < (m - a) % P]

    def row(X, Y, L, T, add=0):
        R = reg(p, n - 4, L, T, False)[1] + X[0] * T[t] * (inv(t, p) - inv(j, p))
        return [(X[a] * Y[b] - X[b] * Y[a]) % p for a, b in cols] + [(R + add) % p]

    W = [row(*s) for s in syms]
    Z, k = M(W, p).nullspace()
    assert k == 1 + (p in CASES), (p, k)
    z = variable(p)
    additions = []
    for arg in args:
        digit, corr = correction(p, *arg)
        print("witness", p, *arg, digit, corr, flush=True)
        for neg in (False, True):
            R = supplement(p, arg[0], z, corr, neg)
            X, Y, L, T, _ = R
            for i in range(2, P, 2):
                from moments import bern

                v = 2 * bern(p, i) * inv(i * factorial(i), p) % p
                assert X[i] * v % p == L[i // 2] and Y[i] * v % p == T[i // 2]
            W.append(row(*R))
            additions.append(R)
    assert M([r[:-1] for r in W], p).rank() == M(W, p).rank() == len(cols), p
    assert equations(p, n, syms, False, additions)[0] is not None
    return (len(additions), int(p in CASES))


if __name__ == "__main__":
    counts = [0, 0]
    for p in range(19, 300, 4):
        if fmpz(p).is_prime():
            counts = [x + y for x, y in zip(counts, verify(p))]
    print("extra symbols and new ranks", *counts)
    assert counts == [60, 3]
    from lifted import check

    total = 0
    for p in range(11, 300, 2):
        if not fmpz(p).is_prime():
            continue
        data = check(p, complete=True)
        total += data[3]
        print("rank", *data, flush=True)
    print("total rows", total)
