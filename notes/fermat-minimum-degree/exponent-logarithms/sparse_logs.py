"""Checks for the moment identity, sparse logarithm estimate and sign projection."""

from math import comb, factorial

from flint import fmpz
from flint import nmod_mat as Matrix
from flint import nmod_poly as Poly

from cauchy import numerators, series


def threshold(t, J=0):
    M = 2**t
    N = 1 + (2 * M - 1) * t
    W = comb(N, 2)
    A = M * (N * J + W)
    B = (2 * M - 1) * W
    H = comb(M + B, M)
    Z = H * (A + M * H + 1)
    return 12 * (N + 1) * (Z + N + 2)


def check_coeffs(p):
    T, inv, _ = series(p)
    z = Poly([0, 1], p)
    log = Poly(inv, p)
    E = [Poly([1], p)]
    for j in range(1, p):
        E.append(E[-1] * (1 + z * inv[j]))
    # One matrix row is one index a. Include both parities.
    powers = []
    diff = []
    V = log
    for a in range(1, p - 1):
        V = (V * log).truncate(p)
        q = V * pow(factorial(a + 1), -1, p)
        val = [int(e[a]) for e in E[:-1]]
        assert all(int(q[k]) * k % p == val[k - 1] for k in range(1, p))
        f = [pow(i, -a, p) for i in range(1, p)]
        u = Poly(f, p)
        mirror = Poly(val, p)
        if a % 2 == 0:
            assert u(1 - z) == -mirror
        else:
            # G_a from the signed binomial transform, independent of E.
            b = Poly(
                [
                    sum(
                        (-1) ** (i - 1) * comb(k, i) * f[i - 1] for i in range(1, k + 1)
                    )
                    % p
                    for k in range(1, p)
                ],
                p,
            )
            assert b.reverse(degree=p - 2) == mirror
            assert b(1 - z) == b and mirror(1 - z) == u
        powers.append(f)
        diff.append([(x - y) % p for x, y in zip(f, val)])
    # The even columns detect every mass-corrected geometric numerator.
    d = T.degree()
    U = list(numerators(p, d))
    coords = []
    for u in U:
        c = [
            -sum(int(u[k - 1]) * pow(k, a, p) for k in range(1, p)) % p
            for a in range(1, p - 1)
        ]
        assert not any(c[::2])
        assert 3 * (1 + next(i for i, x in enumerate(c) if x)) <= p - 2
        coords.append(c)
    C = Matrix(coords, p)
    assert C.rank() == d
    assert C * Matrix(powers, p) == Matrix(
        [[int(u[j]) for j in range(p - 1)] for u in U], p
    )
    assert (C * Matrix(diff, p)).rank() == 0
    for start in (0, 1):
        A = Matrix(diff[start::2], p)
        assert A.nrows() - A.rank() == d + 1 - start
    return d


def distribution(p, t):
    M = 2**t
    assert (p - 1) % M == 0
    z = Poly([0, 1], p)
    log = Poly([0] + [pow(i, -1, p) for i in range(1, p)], p)
    roots = [a for a in range(1, p) if pow(a, M, p) == 1]
    S = [1, 4, 9, 18, 35, 70][:t]
    w = Poly([1], p)
    for a in S:
        w *= z - pow(2, -a, p)
    assert len(S) == t and len(roots) == M
    fs = {a: Poly([0] + [pow(i, -a - 1, p) for i in range(1, p)], p) for a in S}
    vals = {a: z * 0 for a in S}

    def dilation(f, c, q):
        return Poly(
            [
                int(f[i // q]) * pow(c, i // q, p) % p if i % q == 0 else 0
                for i in range(p)
            ],
            p,
        )

    used = 0
    for j in range(t + 1):
        k = 2**j
        q = M // k
        for xi in roots:
            if pow(xi, k, p) != 1:
                continue
            E = [x for x in roots if pow(x, q, p) == xi]
            assert len(E) == q
            assert sum((dilation(log, x, 1) for x in E), z * 0) == dilation(log, xi, q)
            for a in S:
                vals[a] += int(w[j]) * dilation(fs[a], xi, q)
            used += 1
    assert all(v == 0 for v in vals.values())
    assert used == 2 * M - 1
    return used


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("threshold decimal digits", [len(str(threshold(t))) for t in range(1, 5)])
    print("powers", sum(distribution(193, t) for t in range(1, 7)))
    print(
        "numerators",
        sum(check_coeffs(p) for p in range(11, 200, 2) if fmpz(p).is_prime()),
    )
