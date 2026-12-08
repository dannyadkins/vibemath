"""Riemann--Roch obstructions over Z/4 for the remaining squarefree divisors."""

from functools import cache
from itertools import permutations

from finite import (
    CUSPS,
    MOD,
    inventory,
    monomials,
    mul,
    orbit,
    power,
    projective,
    shifts,
    torsion_class,
)


@cache
def digits(n, a):
    return tuple(((a >> j) & 1) + 2 * ((a >> (n + j)) & 1) for j in range(n))


def pack(v):
    n = len(v)
    return sum((x & 1) << i | ((x >> 1) & 1) << (n + i) for i, x in enumerate(v))


@cache
def times(n, a, b):
    x, y = digits(n, a), digits(n, b)
    z = [0] * (2 * n - 1)
    for i, aa in enumerate(x):
        for j, bb in enumerate(y):
            z[i + j] += aa * bb
    for i in reversed(range(n, len(z))):
        for j in range(n):
            if MOD[n] >> j & 1:
                z[i - n + j] -= z[i]
    return pack(z[:n])


@cache
def pw(n, a, j):
    if not j:
        return 1
    v = pw(n, times(n, a, a), j // 2)
    return times(n, a, v) if j % 2 else v


def reduce_row(v, bas):
    for j, b in bas:
        c = v[j]
        if c:
            v = [(x - c * y) % 4 for x, y in zip(v, b)]
    return v


def basis(rows):
    ans = []
    for row in rows:
        v = reduce_row(row, ans)
        j = next((i for i, a in enumerate(v) if a % 2), None)
        if j is not None:
            ans.append((j, [(a * v[j]) % 4 for a in v]))
    return ans


def nullspace(bas, width):
    ans = []
    leads = {j for j, _ in bas}
    for i in range(width):
        if i in leads:
            continue
        v = [int(i == k) for k in range(width)]
        for j, b in reversed(bas):
            v[j] = -sum(x * y for x, y in zip(v, b)) % 4
        ans.append(v)
    return ans


@cache
def xyz_lift(n, point, delta):
    c = max(i for i in range(3) if point[i])
    b = max(i for i in range(3) if i != c and point[i])
    a = 3 - b - c
    u = mul(n, point[a], power(n, point[c], -1)) | (delta << n)
    value = [-x for x in digits(n, pw(n, u, 19))]
    value[0] -= 1
    order = 2 * ((1 << n) - 1)
    w = pw(n, pack(value), pow(19, -1, order))
    xyz = [0] * 3
    xyz[a], xyz[b], xyz[c] = u, w, 1
    return tuple(xyz), a, b


@cache
def evaluate(D, ds, M, perm, shift):
    mons = monomials(M)
    width = len(mons)
    rows = []
    for cusp in range(3):
        up = shift[cusp]
        where = next(
            (k for k, pt in enumerate(D) if pt[0] == 1 and not pt[1][perm[cusp]]), None
        )
        if not up and where is None:
            continue
        c = max(i for i in range(3) if i != perm[cusp])
        b = 3 - perm[cusp] - c
        # At these cusps u is the zero coordinate and w = -1 + O(u^19).
        # Divisibility by u^up*(u-u0) imposes up jets at zero followed
        # by evaluation after the known factor u^up is divided out.
        jets = [[0] * width for _ in range(up + 2)]
        for col, (i, j) in enumerate(mons):
            h = 7 * j // 19
            z = (19 * i + j, 7 * j - 19 * h, M - 19 * i - 8 * j + 19 * h)
            k = z[cusp]
            if k < len(jets):
                jets[k][col] = (-1) ** ((i + h + z[perm.index(b)]) % 2)
        rows += jets[:up]
        if where is not None:
            u = 2 * ds[where]
            rows.append([(x + u * y) % 4 for x, y in zip(jets[up], jets[up + 1])])
    for (n, pt), delta in zip(D, ds):
        if n == 1:
            continue
        xyz, _, _ = xyz_lift(n, pt, delta)
        cols = []
        for i, j in mons:
            h = 7 * j // 19
            exps = (19 * i + j, 7 * j - 19 * h, M - 19 * i - 8 * j + 19 * h)
            val = 1
            for k, t in zip(perm, exps):
                val = times(n, val, pw(n, xyz[k], t))
            cols.append(tuple((-1) ** ((i + h) % 2) * x % 4 for x in digits(n, val)))
        rows.extend(zip(*cols))
    bas = basis(rows)
    assert len(bas) == sum(shift) + sum(n for n, _ in D)
    return nullspace(bas, width)


@cache
def table(M):
    a = monomials(M)
    index = {t: i for i, t in enumerate(monomials(2 * M))}
    pairs = []
    for r, j in a:
        row = []
        for s, k in a:
            h, l = divmod(j + k, 19)
            z = r + s + h
            row.append(
                (
                    index[z, l],
                    index[z + 1, l]
                    if 7 * (j + k) // 19 - 7 * j // 19 - 7 * k // 19
                    else None,
                )
            )
        pairs.append(row)
    return pairs, len(index)


def multiply(M, a, b):
    pairs, L = table(M)
    out = [0] * L
    for i, x in enumerate(a):
        if not x:
            continue
        for j, y in enumerate(b):
            if not y:
                continue
            lo, hi = pairs[i][j]
            out[lo] += x * y
            if hi is not None:
                out[hi] -= x * y
    return [x % 4 for x in out]


def test(D, ds, flip, k):
    U, V = shifts()[k]
    counts = lambda vals: tuple(vals.count(c) for c in CUSPS)
    M = 18 + sum(n for n, _ in D) + len(U)
    perm = (1, 0, 2) if flip else (0, 1, 2)
    A = evaluate(D, ds, M, perm, counts(V))
    B = evaluate(D, ds, M, perm[1:] + perm[:1], counts(U))
    assert len(A) == len(B) == 10
    L = basis([multiply(M, A[0], b) for b in B])
    assert len(L) == len(B)
    eq = []
    for a in A[1:]:
        eq.extend(list(map(list, zip(*(reduce_row(multiply(M, a, b), L) for b in B)))))
    ker = nullspace(basis(eq), len(B))
    assert len(ker) == 1  # unique principal relation mod 2
    return all(sum(a * b for a, b in zip(r, ker[0])) % 4 == 0 for r in eq)


def canonical(D):
    images = []
    for perm in permutations(range(3)):
        img = []
        for n, xyz in D:
            p = projective(n, tuple(xyz[i] for i in perm))
            img.append((n, min(orbit(n, p))))
        images.append(tuple(sorted(img)))
    return min(images)


def verify_sextic():
    # A degree-six residue point has six distinct conjugates. All lifts modulo
    # four are parametrized by the 64 displacements in the free coordinate.
    points = inventory(6)
    assert len(points) == 9
    remaining = []
    for pt in points:
        divisor = (pt,)
        if all(torsion_class(divisor, flip) is not None for flip in (False, True)):
            remaining.append(canonical(divisor))
    target = ((6, (2, 31, 1)),)
    assert remaining == [target] * 3
    keys = [torsion_class(target, flip) for flip in (False, True)]
    assert keys == [7, 11]
    for delta in range(64):
        assert not all(
            test(target, (delta,), flip, k) for flip, k in zip((False, True), keys)
        )
    print(
        "All nine sextic residue points excluded, including 64 lifts of the last symmetry class."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_sextic()
