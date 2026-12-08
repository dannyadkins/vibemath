"""Characteristic-two sieve using the two metacyclic quotient maps of F_19."""

from collections import Counter
from functools import cache
from itertools import combinations_with_replacement

MOD = (0, 3, 7, 11, 19, 37, 67)


@cache
def mul(n, a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a >> n:
            a ^= MOD[n]
    return v


@cache
def power(n, a, e):
    if e < 0:
        assert a
        e %= (1 << n) - 1
    if e == 0:
        return 1
    z = power(n, mul(n, a, a), e // 2)
    return mul(n, a, z) if e % 2 else z


def projective(n, xyz):
    scale = power(n, next(v for v in reversed(xyz) if v), -1)
    return tuple(mul(n, x, scale) for x in xyz)


def orbit(n, xyz):
    pts = [xyz]
    image = tuple(power(n, x, 2) for x in xyz)
    while image != xyz:
        pts.append(image)
        image = tuple(power(n, x, 2) for x in image)
    return pts


def inventory(n):
    result = []
    for a in range(1 << n):
        b = power(n, 1 ^ power(n, a, 19), pow(19, -1, (1 << n) - 1) or 1)
        pt = (a, b, 1)
        pts = orbit(n, pt)
        if len(pts) == n and pt == min(pts):
            result.append((n, pt))
    if n == 1:
        result.append((1, (1, 1, 0)))
    return result


CUSPS = ((1, 0, 0), (1, 1, 0), (1, -1, 0))  # (field degree, t, v), -1 denotes infinity


def quotient_point(n, xyz):
    x, y, z = projective(n, xyz)
    if z == 0:
        return CUSPS[2]
    if x == 0:
        return CUSPS[0]
    if y == 0:
        return CUSPS[1]
    t, v = power(n, x, 19), mul(n, x, power(n, y, 7))
    assert power(n, v, 19) == mul(n, t, power(n, 1 ^ t, 7))
    conj = orbit(n, (t, v))
    assert len(conj) == n
    return (n, *min(conj))


@cache
def monomials(M):
    terms = [
        (19 * i + 8 * j - 19 * (7 * j // 19), i, j)
        for i in range(M // 19 + 1)
        for j in range(19)
    ]
    return tuple((i, j) for weight, i, j in sorted(terms) if weight <= M)


def pivots(rows):
    basis = {}
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in basis:
                basis[p] = row
                break
            row ^= basis[p]
    return basis


def kernel(rows, width):
    basis = pivots(rows)
    result = []
    for i in range(width):
        if i in basis:
            continue
        v = 1 << i
        for j in sorted(basis):
            if (v & basis[j]).bit_count() % 2:
                v |= 1 << j
        result.append(v)
    return tuple(result)


@cache
def space(M, divisor):
    rows = []
    mons = monomials(M)
    for pt, m in Counter(divisor).items():
        n, t, v = pt
        if pt == CUSPS[2]:
            rows.extend(
                1 << k
                for k, (i, j) in enumerate(mons)
                if 19 * i + 8 * j - 19 * (7 * j // 19) > M - m
            )
        elif pt in CUSPS[:2]:
            assert m <= 19
            for order in range(m):
                rows.append(
                    sum(
                        1 << k
                        for k, (i, j) in enumerate(mons)
                        if (19 * i + j if t == 0 else (7 * j) % 19) == order
                    )
                )
        else:
            assert m <= 2
            vals = []
            deriv = []
            for i, j in mons:
                h = 7 * j // 19
                u = mul(n, power(n, t, i), mul(n, power(n, v, j), power(n, 1 ^ t, -h)))
                vals.append(u)
                log_der = (power(n, t, -1) if (i + j) % 2 else 0) ^ (
                    power(n, 1 ^ t, -1) if (j + h) % 2 else 0
                )
                deriv.append(mul(n, u, log_der))
            for column in [vals, deriv][:m]:
                for bit in range(n):
                    rows.append(
                        sum(((z >> bit) & 1) << k for k, z in enumerate(column))
                    )
    ans = kernel(rows, len(mons))
    assert len(ans) == M - sum(n for n, t, v in divisor) - 8
    return ans


@cache
def products(M):
    index = {term: k for k, term in enumerate(monomials(2 * M))}
    mons = monomials(M)
    result = []
    for i, j in mons:
        row = []
        for k, l in mons:
            q, r = divmod(j + l, 19)
            t = i + k + q
            z = 1 << index[t, r]
            if (7 * (j + l)) // 19 - (7 * j) // 19 - (7 * l) // 19:
                z ^= 1 << index[t + 1, r]
            row.append(z)
        result.append(row)
    return result


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


@cache
def product(M, v, w):
    out = 0
    table = products(M)
    for i in bits(v):
        for j in bits(w):
            out ^= table[i][j]
    return out


def remainder(v, basis):
    for i in sorted(basis, reverse=True):
        if v >> i & 1:
            v ^= basis[i]
    return v


@cache
def equivalent(A, B):
    if A == B:
        return True
    assert sum(pt[0] for pt in A) == sum(pt[0] for pt in B)
    M = 18 + sum(pt[0] for pt in A)
    VA, VB = space(M, A), space(M, B)
    s = VA[0]
    quot = pivots(product(M, s, w) for w in VB)
    width = len(monomials(2 * M))
    cols = []
    for w in VB:
        c = 0
        for v in VA[1:]:
            c = (c << width) | remainder(product(M, v, w), quot)
        cols.append(c)
    return len(pivots(cols)) < len(VB)


def shifts():
    slots = {}
    for s in range(3):
        for U in combinations_with_replacement(CUSPS, s):
            for V in combinations_with_replacement(CUSPS, s):
                weight = lambda L: -7 * L.count(CUSPS[0]) + L.count(CUSPS[1])
                slots.setdefault((weight(U) - weight(V)) % 19, (U, V))
    assert len(slots) == 19
    return slots


def torsion_class(D, flip):
    A = []
    B = []
    for n, (x, y, z) in D:
        if flip:
            x, y = y, x
        A.append(quotient_point(n, (x, y, z)))
        B.append(quotient_point(n, (y, z, x)))
    # Cancel common terms before Riemann-Roch (including high multiplicities).
    a, b = Counter(A), Counter(B)
    A = list((a - b).elements())
    B = list((b - a).elements())
    for k, (U, V) in shifts().items():
        if equivalent(tuple(sorted(A + list(V))), tuple(sorted(B + list(U)))):
            return k
    return None
