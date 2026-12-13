"""Independent exact tests for Sections 5 and 7. Python 3.9+, standard library.
No claims about existence of CM cycles or asymptotics are checked here.
"""

from math import gcd, prod
from hashlib import sha256


def sign(j, b):
    return (-1) ** bin(j & b).count("1")


def case(k, mask):
    q = 1 << k
    d = q * q
    # In this ordering the extra points are exactly the smallest even u's,
    # with v=0. The last k+1 of the q/2 even u's have been removed.
    T = list(range(0, q - 2 * (k + 1), 2)) + [q << i for i in range(k)] + [q + 1]
    assert len(set(T)) == q // 2 and all(sign(b % q, b // q) == sign(1, b) for b in T)
    assert {0, q + 1}.union(1 << i for i in range(1, 2 * k)) <= set(T)
    # Direct dot products on the changed positions, no fast transform.
    D = [q * sign(j % q, j // q) - 2 * sum(sign(j ^ 1, b) for b in T) for j in range(d)]
    assert D[1] == 0 and all(D[j] and abs(D[j]) <= 2 * q for j in range(d) if j != 1)
    if k == 5:
        for j in range(d):
            assert D[j] == sum(
                sign(j, b) * sign(b % q, b // q) * (-1 if b in T else 1)
                for b in range(d)
            )
    # Work backwards by dividing by the primitive element.
    backward = [1]
    for _ in range(d - 1):
        x = backward[-1]
        if x & 1:
            x ^= d | mask
        backward.append(x >> 1)
    assert backward[-1] == 1 and set(backward) == set(range(1, d))
    cols = backward[::-1][:-1]
    assert len({x ^ y for x, y in zip(cols, cols[1:] + cols[:1])}) == d - 1
    # Start with last coordinate equal to 1. Each back step divides
    # by a further power of 2. Keep all partial sums on the current scale.
    last, now, total = 1, 1, 1
    for j in backward[1:-1]:
        c = gcd(abs(D[j]), d)
        now *= -D[j] // c
        total = total * (d // c) + abs(now)
        last *= d // c
    assert now % 2 and gcd(last, now) == 1 and last <= total < 2 * last
    B = total * d // 2
    h = sha256(B.to_bytes((B.bit_length() + 7) // 8, "big")).hexdigest()
    return cols, D, last, h


def modrank(A, r):
    rows = [list(row) for row in A]
    depth = 0
    for j in range(len(rows[0])):
        lead = next((l for l in range(depth, len(rows)) if rows[l][j] % r), None)
        if lead is None:
            continue
        rows[lead], rows[depth] = rows[depth], rows[lead]
        a = [x * pow(rows[depth][j], -1, r) % r for x in rows[depth]]
        for i in range(depth + 1, len(rows)):
            rows[i] = [(x - rows[i][j] * y) % r for x, y in zip(rows[i], a)]
        depth += 1
    return depth


def affine(cols, D, p):
    d = len(D)
    u = next(
        a for a in range(2, p) if len({pow(a, j, p) for j in range(p - 1)}) == p - 1
    )
    # A signed label is (shift, slope, intercept) -> (sign, frequency).
    # Assign one character per affine element and shift. Constant otherwise.
    coeff = {}

    def assign(row, col, slope, offset, sgn=1):
        t = (row ^ col, slope % p, offset % p)
        assert t[0] != 0 and t not in coeff
        coeff[t] = (sgn, col)

    assign(cols[1], cols[0], u * u, 0)
    for i in range(2, d - 1):
        assign(cols[i], cols[i - 1], 1, 0)
    assign(cols[0], cols[1], 1, 0)
    assign(cols[0], cols[1], u, 0, -1)
    assign(cols[0], cols[-1], 1, 1)
    assign(cols[0], cols[-1], u, u, -1)
    for t in range(p):
        assign(cols[0], cols[-1], u * u, t)
    # List every coefficient in a nonzero column after character summation.
    # Orthogonality leaves exactly the indicated signed entry times d.
    blocks = {}
    for a in range(1, d):
        for v in range(1, p):
            for b in range(p):
                s, j = coeff.get((a, v, b), (1, 0))
                if j:
                    assert a ^ j
                    blocks.setdefault((a ^ j, j), []).append((s, v, b))
    assert len(blocks) == d
    steps = [blocks[x, y] for x, y in zip(cols[1:], cols)]
    assert steps[0] == [(1, u * u % p, 0)] and all(a == [(1, 1, 0)] for a in steps[1:])
    early = blocks[cols[0], cols[1]]
    late = blocks[cols[0], cols[-1]]

    def matrix(weight):
        return [
            [sum(s for s, v, b in weight if (j * v + b) % p == i) for j in range(p)]
            for i in range(p)
        ]

    A, B = matrix(early), matrix(late)
    num = d ** (d - 3)
    den = prod(2 * D[j] for j in cols[2:])
    g = gcd(num, den)
    num, den = num // g, den // g
    assert num > abs(den) and num & (num - 1) == 0
    # Check that the scalar characters all give nonsingular systems by
    # reduction at a prime where every character splits. For the trivial
    # character use the separate nonzero scalar coming from the diagonal.
    assert not sum(s for s, v, b in early) and sum(s for s, v, b in late) == p
    exp = {pow(u, t, p): t for t in range(p - 1)}
    for r in range(p + 1, 5000):
        if (r - 1) % (p - 1) or den % r == 0 or (p * (p - 1) - 2) % r == 0:
            continue
        if any(r % j == 0 for j in range(2, r)):
            continue

        def evaluate(x, row):
            return sum(s * pow(x, exp[v], r) for s, v, b in row) % r

        roots = [x for x in range(2, r) if pow(x, p - 1, r) == 1]
        if len(roots) != p - 2:
            continue
        if all((den * evaluate(x, early) + num * evaluate(x, late)) % r for x in roots):
            break
    else:
        raise AssertionError("no splitting prime")
    # On the permutation representation impose sum zero by a last row.
    C = [[den * a + num * b for a, b in zip(row1, row2)] for row1, row2 in zip(A, B)]
    C.append([1] * p)
    assert modrank(C, r) == p - 1
    raw = [0]
    for i in range(1, p):
        raw.append(raw[-1] + (-num) ** (i - 1) * den ** (p - 1 - i))
    w = [p * x - sum(raw) for x in raw]
    c = gcd(*w)
    w = [x // c for x in w]
    assert all(not sum(a * b for a, b in zip(row, w)) for row in C)
    assert abs(w[-1] - w[-2]) >= num ** (p - 2)
    assert sum(w) == 0 and all(
        den * (w[i] - w[i - 1]) == -num * (w[i - 1] - w[i - 2]) for i in range(2, p)
    )
    print(
        "p",
        p,
        "new dimension",
        d * d * p * (p - 1),
        "test prime",
        r,
        "return rank",
        p - 2,
        "of",
        p - 1,
        "log2 numerator",
        num.bit_length() - 1,
        "difference lower exponent",
        (num.bit_length() - 1) * (p - 2),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions execute.")
    for k, mask, e in [(5, 9, 7127), (6, 83, 35776), (7, 43, 171997)]:
        cols, D, I, hash_b = case(k, mask)
        assert I == 2**e
        print("k", k, "first power exponent", e, "codimension sha256", hash_b)
        if k == 5:
            for prime in [5, 7, 11, 13, 17]:
                affine(cols, D, prime)
