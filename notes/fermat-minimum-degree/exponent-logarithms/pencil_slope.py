"""Test for triple roots in the moving-slope leading coefficients."""

import sys
from flint import fmpz, nmod_poly as N


def check(p):
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    a = [1] * p
    double = 0
    for d in range(1, p - 1):
        v = [0]
        b = 1
        for j in range(1, d + 1):
            b = (b * (d + 1 - j) * inv[j]) % p
            v.append(a[j] * b % p)
            a[j] = (j * a[j]) % p
        if d + 1 < p:
            a[d + 1] = pow(d + 1, d, p)
        assert v[-1] == pow(d, d - 1, p)
        f = N(v, p)
        r = f.gcd(f.derivative())
        if r.degree():
            double += 1
            t = r.gcd(r.derivative())
            if t.degree():
                T = [int(z) for z, _ in t.roots() if int(z) not in [0, p - 1]]
                assert not T, (p, d, T)
    return double


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for p in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        if fmpz(p).is_prime():
            print(p, p - 2, check(p), flush=True)
