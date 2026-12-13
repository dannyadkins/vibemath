import cech
from motion import *
from itertools import permutations


def det(a):
    return sum(
        (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])
        * prod(row[j] for row, j in zip(a, p))
        for p in permutations(range(len(a)))
    )


def evaluate_q(q, v):
    return [
        sum(
            v[i][a] * v[2 + j][b] * q[i][j][a][b]
            for a, b in product(range(2), repeat=2)
        )
        for i, j in product(range(2), repeat=2)
    ]


def main():
    basis = [tangent(i) for i in range(4)]
    seeds = [
        (-4, -2, 1, 1),
        (-3, -2, 0, 0),
        (-2, -4, 0, 1),
        (-2, -3, 0, 0),
        (0, 0, -3, -2),
        (0, 0, -1, -2),
        (0, 0, -2, -3),
        (0, 0, -2, -1),
    ]
    assert [
        next((key[-1], value) for key, value in t.items() if key[0])
        for block in basis
        for t in block
    ] == [(e, 1) for e in seeds]
    theta_support = {sum(t << i for i, t in enumerate(a)) for a in cech.theta}
    assert theta_support == {0, 10, 13, 7}
    for x in cech.Xgens:
        assert {u ^ x for u in theta_support} == theta_support
    for z in cech.Zgens:
        assert all(bin(u & z).count("1") % 2 == 0 for u in theta_support)
    q = quadrics(basis)
    assert q == [
        [[[0, 2], [-2, 0]], [[0, 0], [2, -2]]],
        [[[-2, 0], [2, 0]], [[2, 0], [4, 2]]],
    ]
    for i, j in product(range(2), repeat=2):
        for x, y in product(basis[i], basis[j + 2]):
            assert primitive(mul(x, y), 0)[1] == minus(primitive(mul(y, x), 0)[1])
    v = cases[0]
    assert evaluate_q(q, v) == [0] * 4
    jac = []
    for i, j in [(0, 1), (1, 1), (2, 1), (3, 1)]:
        z = [list(pair) for pair in v]
        z[i][j] += 1
        jac.append(evaluate_q(q, z))
    assert det(jac) == 64
    print("Projection from chart", int(not cech.reverse))
    print("Four cup matrices", q, "Jacobian minor", det(jac))
    for p, q in ((0, 1), (2, 3)):
        r = lift1(cocycle(p, q), 0)[1]
        assert scalar(r, (1 << p) | (1 << q)) == (-4 if not p else 4)
        print("Pure symbol", p, q, r)
    a, b, c, d = [combine(t, p) for t, p in zip(basis, v)]
    for i, x in enumerate([a, b]):
        for j, y in enumerate([c, d]):
            r = sigma(x, y, 0, 3)
            expect = [
                {},
                {(0, 12, 12, (0, 0, -1, -1)): -2},
                {(0, 3, 3, (-1, -1, 0, 0)): -16},
            ][int(i == j == 0) + 2 * int(i == j == 1)]
            assert r == expect, (r, expect)
            print("Bilinear contribution to symbol 03 from", i, j + 2, r)
    print("Rank two on two scaling variables. Absolute minor", 16 * 2)
    print("Both diagonal entries and all cochain identities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
    cech.reverse = True
    correction.cache_clear()
    main()
