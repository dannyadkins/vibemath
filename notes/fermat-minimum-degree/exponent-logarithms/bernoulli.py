"""Deep direction and the two extra moments in binomial coordinates."""

from math import comb, factorial
from flint import fmpq, nmod_poly
from certificate import wild
from fourth import deep, standard_pair


def check(p):
    P = p - 1
    g = P // 2
    b = fmpq.bernoulli(p - 3)
    B = int(b.numerator) * pow(int(b.denominator), -1, p) % p
    assert B
    work = 0
    X = nmod_poly([0, 1], p)
    for r in range(1, p - 1):
        u = pow(1 + r, -1, p)
        I = [i for i in range(1, p) if i + (r * i % p) < p]
        q = (pow(pow(r, r, p * p) * pow(1 + r, -1 - r, p * p), P, p * p) - 1) // p
        assert bool(q) == wild(p, r)
        H = nmod_poly([1], p)
        for i in I:
            H *= 1 - X * pow(i, -1, p)
        assert not (H * H(-X) - (1 - X**P))
        assert sum(pow(i, -1, p) for i in I) % p == q
        assert sum(pow(i, -3, p) for i in I) % p == -r * (1 + r) * B % p
        twist = pow(int(H[g]), -1, p)
        D = (
            X**g
            + twist
            * nmod_poly(
                [pow(-q, n, p) * pow(factorial(n), -1, p) % p for n in range(g)], p
            )
            - H * twist
        )
        assert D.degree() < g and not any(D[n] for n in range(3)) and D[3]
        scale = pow(int(D[3]), -1, p)
        D *= scale
        if q and g > 14:
            old = deep(p, r)
            assert old and all(D[j] == old[j] for j in range(g))
            work += 1
        if not q:
            # Half-interval endpoint with (v/v0)^p having quadratic coefficient beta.
            beta = -pow(1 + r, 3, p) * pow(2 * r, -1, p) % p
            assert twist == -pow(-beta, g, p) * pow(factorial(g), -1, p) % p

        def moments(F):
            A = F.mul_low(H.inverse_series_trunc(g), g)
            return [int(A[j]) * pow(u, j - 1, p) % p for j in range(g)]

        def verify(F):
            v = moments(F)
            assert not any(v[:3]) and not v[4]
            assert (6 * v[6] + B * u * (1 - u) * v[3]) % p == 0
            for k in range(-1, 6):
                L = sum(
                    comb(i + r * i % p, i)
                    * pow(i * (1 + r), -k, p)
                    * int(F(i))
                    * pow(i, -1, p)
                    * pow(u, i, p)
                    * pow(1 - u, i * r % p, p)
                    for i in I
                )
                assert v[k + 1] == -L % p

        verify(D)
        if q:
            verify(nmod_poly(list(standard_pair(p, r)), p))
    print(p, "quotients", p - 2, "comparisons with wild integration", work)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (23, 29, 31, 41, 47, 59, 61, 83, 97, 101, 127):
        check(p)
