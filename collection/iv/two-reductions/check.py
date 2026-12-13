"""Two reductions and the integral cycle map. Python 3.9+."""

from math import isqrt, prod
from itertools import combinations, product


def prime(q):
    return q > 1 and all(q % a for a in range(2, isqrt(q) + 1))


def primes(n):
    q = 2 * n + 1
    while True:
        if q > 13 and prime(q):
            yield q
        q += 2 * n


def rotation(n, q):
    return next(
        t
        for t in range(2, q)
        if pow(t, n, q) == 1 and all(pow(t, j, q) != 1 for j in range(1, n))
    )


def perm(n):
    s = list(range(n))
    s[0], s[1] = s[1], s[0]
    return [[(i + 1) % n for i in range(n)], [s[(s[i] + 1) % n] for i in range(n)]]


def label(n, q, c):
    x = rotation(n, q)
    out = [0] * n
    i = 0
    for j in range(n):
        out[i] = pow(x, j, q)
        i = c[i]
    assert all(out[c[i]] == x * out[i] % q for i in range(n))
    return x, out


def reduction(n, q):
    h = (q - 1) // 2
    eta = [pow(x - 1, h, q) for x in range(q)]
    spectrum = []
    for a in range(1, n):
        b = a * (q - 1) // n
        z = -sum(pow(x, b, q) * eta[x] for x in range(1, q)) % q
        assert bool(z) == (2 * a > n)
        spectrum.append(z)
    # Separation by binary digits, including characters of imprimitive order.
    assert (
        len(
            {
                tuple(spectrum[(a * 2**j) % n - 1] != 0 for j in range(n.bit_length()))
                for a in range(1, n)
            }
        )
        == n - 1
    )
    return spectrum


def orbits(n):
    gens = perm(n)
    states = {(0, 1)}
    stack = list(states)
    while stack:
        i, j = stack.pop()
        for s in gens:
            t = s[i], s[j]
            if t not in states:
                states.add(t)
                stack.append(t)
    assert len(states) == n * (n - 1)
    # Compute the full sign block of the inverse intersection pairing mod 2.
    # Ambient coordinates F,H,E_1,...,E_n,E_infty.
    r = n - 1
    d = (n + 1) // 2
    l = n + 3
    cols = [1 << (l - 1), (1 << (l - 1)) ^ 1, 2, 2 ^ (d % 2) ^ ((1 << l) - 4)]
    cols.extend((1 << (j + 2)) ^ (1 << (l - 1)) for j in range(r))

    def pair(x, y):
        return (
            ((x & 1) * (y >> 1) + (y & 1) * (x >> 1) + d * (x >> 1) * (y >> 1))
            + bin((x & y) >> 2).count("1")
        ) % 2

    mat = [
        sum(pair(x, y) << j for j, y in enumerate(cols)) | (1 << (i + l))
        for i, x in enumerate(cols)
    ]
    for j in range(l):
        pivot = next(i for i in range(j, l) if (mat[i] >> j) & 1)
        mat[pivot], mat[j] = mat[j], mat[pivot]
        for i in range(l):
            if i != j and (mat[i] >> j) & 1:
                mat[i] ^= mat[j]
    assert [x >> (l + 4) for x in mat[4:]] == [
        ((1 << r) - 1) ^ (1 << j) for j in range(r)
    ]
    return len(states)


def chart():
    chars = [0] * 3 + [1] * 3 + [2] * 3 + [3] * 3
    Q = [
        [(0, 0, 0, 1)],
        [(0, 0, 0, 2)],
        [(6, 6, 6, 7)],
        [(6, 6, 6, 8)],
        [(0, 0, 3, 5), (0, 6, 4, 9)],
        [(0, 6, 3, 9), (0, 6, 4, 10)],
    ]
    for f in Q:
        for i, j, k, l in f:
            assert chars[i] ^ chars[j] ^ chars[k] ^ chars[l] == 0
    for g in (1, 2, 3):
        assert sum(bin(g & c).count("1") % 2 for c in chars) == 6
    for cols in combinations(range(1, 13), 6):
        assert prod(j - i for i, j in combinations(cols, 2)) % 13
    for p in (31, 41):
        for x, y in product(range(p), repeat=2):
            if not (x or y):
                continue
            z = [1, 0, 0, x, y, 0, 1, 0, 0, 0, 0, 0]

            def value(f):
                return sum(prod(z[i] for i in m) for m in f) % p

            def derivative(f, j):
                return value(
                    [m[:h] + m[h + 1 :] for m in f for h, i in enumerate(m) if i == j]
                )

            assert not any(map(value, Q))
            J = [[derivative(f, j) for j in (1, 2, 7, 8, 5, 9, 10)] for f in Q]
            assert J[:4] == [[int(i == j) for j in range(7)] for i in range(4)]
            assert J[4:] == [[0, 0, 0, 0, x, y, 0], [0, 0, 0, 0, 0, x, y]]
    print("924 minors, invariant monomials and Jacobian at 2640 nonzero pairs")


def two_sizes(n, m):
    """Use common roots at each place, including coincident character fractions."""
    from math import lcm
    from fractions import Fraction

    L = lcm(n, m)
    stream = primes(L)
    c, d = perm(n)[0], perm(m)
    count = 0
    for place in (0, 1):
        q = next(stream)
        z = rotation(L, q)
        for k, cycle in ((n, c), (m, d[place])):
            w = pow(z, L // k, q)
            row = [0] * k
            i = 0
            for j in range(k):
                row[i] = pow(w, j, q)
                i = cycle[i]
            assert len(set(row)) == k and all(
                row[cycle[i]] == w * row[i] % q for i in range(k)
            )
        common = {}
        for k in (n, m):
            residues = reduction(k, q)
            for a in range(1, k):
                digits = tuple(
                    residues[(a * 2**j) % k - 1] != 0 for j in range(L.bit_length())
                )
                t = Fraction(a, k)
                assert common.setdefault(digits, t) == t
                count += 1
    # The two simultaneous rotations generate a transitive action on all pairs.
    stack = [(0, 0)]
    states = set(stack)
    while stack:
        i, j = stack.pop()
        for t in d:
            step = c[i], t[j]
            if step not in states:
                states.add(step)
                stack.append(step)
    assert len(states) == n * m
    return count


def tower(r):
    """Enumerate defects, invariant classes and transfer on a small tower."""
    swap = [j * r + i for i in range(r) for j in range(r)]

    def transpose(x):
        return sum(((x >> k) & 1) << v for k, v in enumerate(swap))

    omega = sum(1 << k for k, v in enumerate(swap) if k != v)

    def representative(x):
        return min(x, x ^ omega)

    all_classes = set()
    fixed = set()
    symmetric = set()
    norms = set()
    for x in range(1 << (r * r)):
        a = representative(x)
        b = transpose(x)
        all_classes.add(a)
        if a == representative(b):
            fixed.add(a)
        if x == b:
            symmetric.add(a)
        norms.add(representative(x ^ b))
    assert norms < symmetric < fixed < all_classes
    result = [len(x).bit_length() - 1 for x in (symmetric, all_classes, fixed, norms)]
    assert result == [
        r * (r + 1) // 2 - 1,
        r * r - 1,
        r * (r + 1) // 2,
        r * (r - 1) // 2 - 1,
    ]
    print("symmetric quotient, full quotient, invariants, transfer ranks", result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    chart()
    size = count = 0
    for n in range(5, 102, 2):
        size += orbits(n)
        stream = primes(n)
        p, q = next(stream), next(stream)
        c, d = perm(n)
        a, u = label(n, p, c)
        b, v = label(n, q, d)
        R = [x + p * ((y - x) * pow(p, -1, q) % q) for x, y in zip(u, v)]
        assert [x % p for x in R] == u and [x % q for x in R] == v
        X, Y = reduction(n, p), reduction(n, q)
        count += len(X) + len(Y)
        if n == 5:
            print(
                "n",
                n,
                "primes",
                p,
                q,
                "roots",
                a,
                b,
                "labels",
                R,
                "eigenvalue residues",
                X,
                Y,
            )
    print(
        "49 odd sizes from 5 through 101,",
        size,
        "ordered pairs and",
        count,
        "character residues",
    )

    tower(4)
    sizes = range(3, 18, 2)
    count = sum(two_sizes(n, m) for n in sizes for m in sizes)
    print("64 ordered pairs of odd sizes from 3 through 17,", count, "character tests")
