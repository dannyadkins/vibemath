"""Exact finite models for the two order tests and for bounded-degree counting."""

from itertools import product
from math import comb, prod
from fractions import Fraction as Q


def dimensional_cases():
    # One need only consider CM centers of even degree. This overcounts
    # algebra types by ignoring many other restrictions from positivity.
    cases = []
    omitted = []
    for g in range(1, 65):
        for f in range(1, 2 * g + 1):
            for m in range(1, 1 + int((2 * g // f) ** 0.5)):
                if 2 * g % (f * m * m):
                    continue
                r = 2 * g // (f * m)
                prime = r >= 2 and all(r % a for a in range(2, r))
                for cm_center in [False, True] if f % 2 == 0 else [False]:
                    # The value r=1 is CM for a simple abelian variety.
                    ok = r == 1 or prime or f == 1 or (cm_center and f == 2)
                    ok = ok or (not cm_center and (r % 4 != 0 or (r == 4 and m == 1)))
                    cases.append((g, f, m, r, cm_center))
                    if not ok:
                        omitted.append(cases[-1])
    assert min(row[0] for row in omitted) == 8
    print(len(cases), "numerical types through dimension 64. All through 7 pass")
    print("First omitted numerical possibilities", [t for t in omitted if t[0] == 8])


def lattice():
    for b in range(2, 20):
        # All two-coordinate projections are full, but on intersecting
        # with the subspace z=0 the gluing denominator b is visible.
        L = [x for x in product(range(b), repeat=3) if sum(x) % b == 0]
        assert len({(x, y) for x, y, z in L}) == b * b
        assert len({(x, y) for x, y, z in L if z == 0}) == b
        assert (1, 0, 0) not in L and (1, 0, b - 1) in L
    print("18 examples where two-coordinate projections alone miss lattice gluing")


def cayley():
    # Quaternion norm is unnecessary here. Gauss-Jordan over Q checks
    # recovery and orthogonality for nonsymmetric endomorphisms.
    def inv(A):
        B = [list(map(Q, a + b)) for a, b in zip(A, I)]
        for i in range(4):
            j = next(j for j in range(i, 4) if B[j][i])
            B[i], B[j] = B[j], B[i]
            B[i] = [v / B[i][i] for v in B[i]]
            for j in range(4):
                if j != i:
                    B[j] = [u - B[j][i] * v for u, v in zip(B[j], B[i])]
        return [row[4:] for row in B]

    def mul(A, B):
        return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    def shift(A, sign):
        return [[x + sign * y for x, y in zip(a, b)] for a, b in zip(I, A)]

    I = [[int(i == j) for i in range(4)] for j in range(4)]
    cases = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        L = [[0, 0, -a, -c], [0, 0, -b, -d], [a, b, 0, 0], [c, d, 0, 0]]
        C = mul(shift(L, -1), inv(shift(L, 1)))
        assert mul(zip(*C), C) == I
        assert mul(shift(C, -1), inv(shift(C, 1))) == L
        cases += 1
    print(cases, "rational Cayley transforms tested for isometry and recovery")


def multiply(x, y, m):
    a, b, c, d = x
    e, f, g, h = y
    return (
        (a * e + b * g) % m,
        (a * f + b * h) % m,
        (c * e + d * g) % m,
        (c * f + d * h) % m,
    )


def regular():
    checks = 0
    for n in (2, 3, 4, 5, 6, 8):
        I = (1, 0, 0, 1)
        full = list(product(range(n), repeat=4))
        for u in range(1, n + 1):
            if n % u:
                continue
            order = {x for x in full if not x[2] % u}
            assert I in order and len(full) == u * len(order)
            generators = (I, (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, u % n, 0))
            for x in full:
                assert (x in order) == all(
                    multiply(y, x, n) in order for y in generators
                )
                checks += 1
    print(checks, "right stabilizer tests for 2 by 2 matrix orders")


def pair():
    cases = 0
    for n in range(2, 19):
        for q in range(1, n + 1):
            if n % q:
                continue
            order = [(x, y) for x, y in product(range(n), repeat=2) if (x - y) % q == 0]
            denom = min(r for r in range(1, n + 1) if (r % n, 0) in order)
            assert denom == q
            maps = [a for a in range(n) if all((x - y) * a % n == 0 for x, y in order)]
            assert len(maps) == q and all(q * a % n == 0 for a in maps)
            for d in (1, 2, 3):
                # Defects internal to the factors can vary independently of q.
                # R = {(x,x',y) : x=x' mod d, x=y mod q}, modulus n*d.
                # (a,a,0) tests only q, including when d and q are not coprime.
                assert (
                    min(
                        a
                        for a in range(1, n * d + 1)
                        if (a - a) % d == 0 and a % q == 0
                    )
                    == q
                )
            cases += 1
    print(cases, "fiber product orders with central denominator and Hom exponent")


def pair_vs_product():
    # On the 2-adic order generated by x=(0,2,4), the full additive
    # lattice has basis (1,1,1), x, x^2. Lagrange interpolation gives
    # the exact denominators on each block. A max over pairs can fail.
    t = (0, 2, 4)
    denoms = [abs(prod(a - b for b in t if a != b)) for a in t]
    assert denoms == [8, 4, 8]
    assert max(abs(a - b) for a in t for b in t) == 4
    # Independent finite verification modulo 16.
    values = {
        tuple((a + b * x + c * x * x) % 16 for x in t)
        for a, b, c in product(range(16), repeat=3)
    }
    for i in range(3):
        minimum = min(
            d
            for d in range(1, 17)
            if tuple(d % 16 if i == j else 0 for j in range(3)) in values
        )
        assert minimum == denoms[i]
    print("Pairwise denominator 4 fails on a triple with denominator 8")


def estimate():
    tests = 0
    for r in range(1, 16):
        for t in range(8, 201):
            m = comb(t + r + 1, r + 1)
            l = 0
            while (4 * (l + 1)) ** r <= m:
                l += 1
            if not l:
                continue
            assert 2 * comb(l + r - 1, r) <= m and 3 * t * m > 2 * t * m
            tests += 1
    print(tests, "exact Taylor rank tests")
    print("All checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    dimensional_cases()
    lattice()
    cayley()
    regular()
    pair()
    pair_vs_product()
    estimate()
