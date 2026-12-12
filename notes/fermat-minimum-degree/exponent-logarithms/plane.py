"""Test the plane interpolation formula using independent dense matrices."""

from math import comb, factorial

from flint import fmpz
from flint import nmod_mat as Matrix
from flint import nmod_poly as Poly


def check(p):
    P = p - 1
    g = p // 2

    def inv(a):
        return pow(a, -1, p)

    X = Poly([0, 1], p)
    ell = Poly([0] + [inv(i) for i in range(1, p)], p)
    h = ell // (X * (1 - X))
    h = h // h.gcd(h.derivative())
    assert h.degree() >= g - 1
    I = [(a, b) for a in range(1, P) for b in range(1, p - a)]
    # Evaluation at every center simultaneously by remainders modulo h.
    base = [X**a * (1 - X) ** b % h for a, b in I]
    jets = []
    count = 0
    for N in range(2, P + 1):
        for i in range(N - 1):
            t = N - 2 - i
            scale = [pow(a, i, p) * pow(b, t, p) % p for a, b in I]
            jets.extend(
                [
                    [int(f[k]) * u % p for f, u in zip(base, scale, strict=True)]
                    for k in range(h.degree())
                ]
            )
        if h.degree() <= P - N:
            continue
        j = P - 1 - N
        # rank (65), omitting a common unit per root
        if p <= 23:
            assert Matrix(jets, p).rank() == len(I) - (j + 1) * (j + 2) // 2
        d = []
        for a, b in I:
            q = a + b
            v = (-1) ** q * comb(N - 1, a) * comb(p - 2 - a, b - 1) % p
            f = -b * comb(q, a) * inv(factorial(j + 2))
            for i in range(2, j + 3):
                f = f * (a + i) % p
            assert v == f % p
            d.append(v)
        # Test (66) modulo h, including all the x differences.
        F = X
        for t in range(N - 1):
            if t:
                # Track Y(1-Y)^(p-2) at Y=1-X in the polynomial ring
                F = -((1 - X) * F.derivative())
            else:
                F = (1 - X) * X ** (p - 2)
            for i in range(N - 1 - t):
                if p > 23 and i not in (0, N - 2 - t):
                    continue
                actual = sum(
                    (u * pow(a, i, p) * pow(b, t, p) % p) * f
                    for (a, b), u, f in zip(I, d, base, strict=True)
                )
                assert actual == (F % h if not i else 0)
        count += len(I)
    print("plane", p, len(I), h.degree(), count, flush=True)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(sum(check(p) for p in range(11, 44) if fmpz(p).is_prime()))
