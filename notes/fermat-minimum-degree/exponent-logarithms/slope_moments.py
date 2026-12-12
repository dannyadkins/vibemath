"""Compare the ramified slope calculation with direct expansion."""

from math import comb
from flint import nmod_poly as Poly
from cauchy import series
from weighted import factorials
from slope import primes


def elementary(p):
    P = p - 1
    for x in range(2, p):
        L = {
            j: sum(pow(a, -j, p) * pow(x, a, p) for a in range(1, p)) % p
            for j in range(-2, 4)
        }
        assert L[0] == 0
        assert (L[-1] * (1 - x) - x) % p == 0
        assert (L[-2] * (1 - x) ** 2 - x * (1 + x)) % p == 0
        if x == 2:
            assert (L[1] ** 2 + 4 * L[2]) % p == 0
        m = -x % p
        for k in [1, 2]:
            d = P - k
            for j in range(-2, 2):
                t = (
                    sum(
                        comb(d, a) * pow(m, a, p) * pow(a, d - j, p)
                        for a in range(1, d + 1)
                    )
                    % p
                )
                assert ((k == 2) + 1) * t % p == (
                    (L[j] + 3 * L[j + 1] + 2 * L[j + 2])
                    if k == 2
                    else (L[j] + L[j + 1])
                ) % p
    return p - 2


def compare(p, k, m, nonlinear, inv, B, F, I):
    P = p - 1
    d = P - k
    X = Poly([0, 1], p)
    # v = log(1+w), w=exp(v)-1, h(v) starts at degree k.
    w = Poly([0] + I[1:], p)
    v = Poly([0] + [inv[i] * (-1) ** (i - 1) for i in range(1, p)], p)
    r = Poly([1] + [(m + i * i) % p for i in range(1, d)], p)
    h = X**k * r

    def trunc(f):
        return f.truncate(p)

    def sub(f, g):
        ans = 0 * X
        for i in range(f.degree(), -1, -1):
            ans = trunc(ans * g) + int(f[i])
        return ans

    # The coefficient of a^i in (exp(a*h)-1)/a after the variable change.
    hv = sub(h, v)
    C = []
    power = hv
    for i in range((P - 1) // k if nonlinear else 1):
        C.append(trunc(power * v.derivative() * I[i + 1]) // (X**k))
        power = trunc(power * hv)
    # Signed Stirling coefficients.
    S = [X * 0 + 1]
    for j in range(1, d + 1):
        S.append(S[-1] * (X - j + 1))
    # Construct R_l as a polynomial in a.
    R = [X * 0 for _ in range(d)]
    fall = X * 0 + 1
    for j in range(d):
        cj = Poly([int(f[j]) for f in C], p)
        for l in range(j, d):
            R[l] += int(S[d - j][d - l]) * fall * cj
        fall *= d - j - X
    for l, A in enumerate(R):
        b = l // k if nonlinear else 0
        assert A.degree() <= l + b
        assert int(A[0]) == int(r[l]) * F[d] * I[d - l] % p
        if nonlinear and l % k == 0:
            assert int(A[l + b]) == (-1) ** l * I[b + 1] % p
        # The linear coefficient in the same expansion.
        H = sum(inv[d - l + 1 : d + 1])
        a = -int(A[0]) * H
        for j in range(l):
            i = l - j
            a += int(R[j][0]) * B[i] * inv[i] * (comb(d - j, i) - 1)
        if nonlinear and l >= k:
            a += F[d] * I[d - l] * inv[2] * int((r * r)[l - k])
        assert int(A[1]) == a % p, (p, k, m, nonlinear, l, A, a % p)
    count = 0
    for a in range(1, d + 1):
        G = 0 * X
        hh = h
        for i in range(1, len(C) + 1):
            G += pow(a, i - 1, p) * I[i] * hh
            hh = trunc(hh * h)
        Z = trunc(G * w**a)
        # Variable U in the expressions below. The top power of v
        # in G*(exp(v)-1)^a exp(a*(U-1)*v) yields the digit.
        y = (X - 1) * a
        z = sum(int(Z[P - i]) * I[i] * y**i for i in range(d - a + 1))
        left = z * S[a](a * X) * I[a]
        right = Poly(
            [0]
            + [
                comb(d, a) * pow(a, d - l, p) * int(R[l](a)) * I[d] % p
                for l in range(d - 1, -1, -1)
            ],
            p,
        )
        assert left == right, (p, k, m, nonlinear, a, left, right)
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    checks = polys = 0
    for p in primes(43):
        _, inv, B = series(p)
        F, I = factorials(p, inv)
        for k in range(2, p - 1):
            for mode in [False, True]:
                for m in [1, p - 2]:
                    polys += compare(p, k, m, mode, inv, B, F, I)
                    checks += 1
    print("digits", checks, polys)
    print("sums", sum(elementary(p) for p in primes(131)))
