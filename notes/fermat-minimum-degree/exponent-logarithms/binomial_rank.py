"""Exact finite checks for the bounded-interval and moving-index formulas."""

from math import comb, factorial

from flint import fmpz, fmpz_mat
from flint import nmod_poly as Poly


def pascal(limit):
    total = 0

    def visit(cols, rows):
        nonlocal total
        n = len(cols) + len(rows)
        if len(cols) == len(rows):
            m = fmpz_mat([[comb(i, j) for j in cols] for i in rows])
            assert m.det() > 0
            total += 1
            return
        if len(cols) < limit:
            visit(cols + [n], rows)
        visit(cols, rows + [n])

    visit([0], [])
    return total


def path_bound(M, L, N):
    # Maximize the total cost of any first-line run, allowing the worst
    # permitted lookahead at every step. Keep the contribution from L alone.
    # For a positive drop s the step cost is
    # floor(k/L) - floor((k+s)/L) + floor((s+M)/L).
    assert 4 * M < L
    best = [0]
    for n in range(1, N + 1):
        best.append(
            max(0, max(best[k] + k // L - n // L + (n - k + M) // L for k in range(n)))
        )
        assert (best[-1] - 1) * L**2 <= 2 * M * n
    return max(best)


def shifted(p, a):
    # Work exactly through degree p-1, before taking a characteristic-zero
    # limit. A Laurent tail is stored as an ordinary series starting at -m.
    assert a % 2 == 1
    m = 5
    z = Poly([0, 1], p)
    L = Poly([0] + [pow(i, -1, p) for i in range(1, p)], p)
    I = Poly([1] * p, p)
    log_unit = L // z
    c = [factorial(a + h) * pow(factorial(a), -1, p) % p for h in range(-m, p - a)]
    e = Poly([pow(factorial(i), -1, p) for i in range(p)], p)
    f = [0] * (a - m) + [pow(i, 3, p) for i in range(a - m, p)]
    t = p - a + m
    sign = Poly([(-1) ** ((h - m) % 2) * f[a - m + h] for h in range(t)], p)
    y = Poly(f[a - m :], p)
    # Compare the ordinary binomial matrix to the transformed series
    # and to the factorial normalization at the moving offset.
    b = Poly(
        [
            sum((-1) ** (j - 1) * comb(k, j) * f[j] for j in range(1, k + 1)) - f[k]
            for k in range(a - m, p)
        ],
        p,
    )
    x = I.pow_mod(a - m + 1, z**t)
    g = (-z * I).truncate(t)
    assert b == (((-1) ** m * x * y.compose_mod(g, z**t)).truncate(t) - y)
    norm = Poly([int(sign[i]) * pow(c[i], -1, p) % p for i in range(t)], p)
    w = Poly([int(b[i] + y[i]) * pow(c[i], -1, p) % p for i in range(t)], p)
    assert w == (norm * e).truncate(t)
    # Check the offset expansion of the elementary symmetric terms.
    fac = factorial(a) % p
    x = (z ** (m + 1)) * I * log_unit.pow_mod(a, z**t)
    for off in (0, 2, 4):
        v = (x * L.pow_mod(off, z**t) * pow(factorial(a + off), -1, p) * fac).truncate(
            t
        )
        w = Poly([1], p)
        for j in range(1, p):
            if j >= a - m:
                assert w[a + off] * fac == v[j - a + m]
            w *= 1 + z * pow(j, -1, p)
    return t


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("positive minors", pascal(10))
    print(
        "max path costs",
        [
            path_bound(M, L, 1200)
            for M, L in ((2, 11), (5, 23), (10, 43), (20, 97), (4, 121))
        ],
    )
    print(
        "offset checks",
        sum(
            shifted(p, a)
            for p in range(17, 128, 2)
            if fmpz(p).is_prime()
            for a in range(7, p - 5, 2)
        ),
    )
