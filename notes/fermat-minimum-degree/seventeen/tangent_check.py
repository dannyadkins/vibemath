"""Finite tangent calculation for quadratic and cubic divisors at exponent 17."""

from collections import Counter
from itertools import permutations

MODULI = (0, 3, 7, 11)
TRIPLES = [
    (i, j, 17 - i - j)
    for i in range(1, 16)
    for j in range(1, 17 - i)
    if (j - 3 * i) % 17 == 0
]
PERMS = tuple(permutations(range(3)))


def mul(n, a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= MODULI[n]
    return v


def power(n, a, k):
    if not k:
        return 1
    if not a:
        return 0
    k %= (1 << n) - 1
    result = 1
    for _ in range(k):
        result = mul(n, result, a)
    return result


def places(n):
    result = []
    order = (1 << n) - 1
    for x in range(1 << n):
        y = power(n, 1 ^ power(n, x, 17), pow(17, -1, order) or 1)
        orbit = [(x, y, 1)]
        while True:
            pt = tuple(mul(n, a, a) for a in orbit[-1])
            if pt == orbit[0]:
                break
            orbit.append(pt)
        if len(orbit) == n and orbit[0] == min(orbit):
            result.append((n, orbit[0]))
    if n == 1:
        result.append((n, (1, 1, 0)))
    return result


def divisors(d):
    pts = [pt for n in range(1, d + 1) for pt in places(n)]

    def extend(left, start):
        if not left:
            yield ()
        for k in range(start, len(pts)):
            n, _ = pts[k]
            if n <= left:
                for rest in extend(left - n, k):
                    yield (pts[k],) + rest

    return extend(d, 0)


def jets(n, xyz, m, triple):
    if n == 1:
        zero = xyz.index(0)
        degree = triple[zero] - 1
        # The nonconstant nonzero coordinate is 1+O(u^17).
        return 1 << degree if degree < m else 0
    assert m == 1 and xyz[2] == 1
    i, j, _ = triple
    return mul(n, power(n, xyz[0], i - 1), power(n, xyz[1], j - 17))


def survivors(D):
    blocks = list(Counter(D).items())
    rows = []
    for perm in PERMS:
        matrix = []
        for triple in TRIPLES:
            ordered = tuple(triple[i] for i in perm)
            row = 0
            for (n, xyz), multiplicity in blocks:
                row = (row << (n * multiplicity)) | jets(n, xyz, multiplicity, ordered)
            matrix.append(row)
        rows.append(matrix)
    dimension = sum(n for n, _ in D)
    result = []
    for delta in range(1, 1 << dimension):
        vectors = {
            sum((bin(delta & row).count("1") % 2) << j for j, row in enumerate(matrix))
            for matrix in rows
        } - {0}
        if len(vectors) <= 1:
            result.append(delta)
    return result


def verify():
    assert len(TRIPLES) == 8 and [len(places(n)) for n in (1, 2, 3)] == [3, 1, 2]
    for d, total in [(2, 7), (3, 15)]:
        Ds = list(divisors(d))
        assert len(Ds) == total
        for D in Ds:
            three_cusps = len(set(D)) == 3 and all(n == 1 for n, _ in D)
            assert survivors(D) == ([7] if three_cusps else []), D
        print(f"Checked {total} residue divisors of degree {d}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
