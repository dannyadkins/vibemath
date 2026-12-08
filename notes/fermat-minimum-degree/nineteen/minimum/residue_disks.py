"""Enumerate degree-eleven residue divisors and impose the two quotient ranks."""

from functools import cache
from hermitian import JetRing, PERMS, chart, class_vector, field, triples
from verify17 import basis, remainder


@cache
def places(n):
    F = field(n)
    out = []
    if n == 1:
        return tuple((1, p) for p in [(0, 1, 1), (1, 0, 1), (1, 1, 0)])
    for x in range(1, 1 << n):
        orbit = {F.power(x, 1 << i) for i in range(n)}
        if min(orbit) != x or len(orbit) != n:
            continue
        y = F.power(1 ^ F.power(x, 19), pow(19, -1, F.order))
        out.append((n, (x, y, 1)))
    return tuple(out)


def divisors(d):
    pp = sum((places(n) for n in range(1, d + 1)), ())

    def enum(left, i):
        if not left:
            yield ()
            return
        for j in range(i, len(pp)):
            n = pp[j][0]
            if n > left:
                break
            for m in range(1, left // n + 1):
                for rest in enum(left - m * n, j + 1):
                    yield ((pp[j], m),) + rest

    return enum(d, 0)


@cache
def cols(P, m, k):
    n, xyz = P
    a, b, c = chart(xyz)
    F = field(n)
    out = [0] * (n * m)
    r = JetRing(n, 2, m)
    U = r.add(r.const(xyz[a]), r.t)
    Y = r.add(r.one, r.pow(U, 19))
    V = r.pow(Y, pow(19, -1, r.exp))
    assert r.at(V, 0) == xyz[b]
    for s, perm in enumerate(PERMS):
        for j, t in enumerate(triples(k)):
            i1, i2 = t[perm.index(a)], t[perm.index(b)]
            f = r.mul(r.pow(U, i1 - 1), r.pow(V, (i2 - 19) % r.exp))
            for z in range(m):
                coeff = r.at(f, z)
                for bit in range(n):
                    out[z * n + bit] |= F.traces[F.product(coeff, 1 << bit)] << (
                        9 * s + j
                    )
    return out


def xor_columns(vectors, delta):
    out = 0
    while delta:
        low = delta & -delta
        out ^= vectors[low.bit_length() - 1]
        delta ^= low
    return out


def possible(D, level, off7, off2):
    W7 = known_direction(7, level)
    W2 = known_direction(2, level)
    cs7 = sum((cols(p, m, 7) for p, m in D), [])
    cs2 = sum((cols(p, m, 2) for p, m in D), [])
    bs = basis([W7 << (9 * j) for j in range(6)])
    v = remainder(off7, bs)
    cs = [remainder(c, bs) for c in cs7]
    piv = {}
    kernel = []
    for i, c in enumerate(cs):
        witness = 1 << i
        while c.bit_length() in piv:
            w, k = piv[c.bit_length()]
            c ^= w
            witness ^= k
        if not c:
            kernel.append(witness)
        else:
            piv[c.bit_length()] = (c, witness)
    rep = 0
    while v:
        if v.bit_length() not in piv:
            return []
        w, k = piv[v.bit_length()]
        v ^= w
        rep ^= k
    res = []
    for k in range(1 << len(kernel)):
        dy = rep ^ xor_columns(kernel, k)
        vec = off2 ^ xor_columns(cs2, dy)
        if len(basis([W2] + [(vec >> (9 * j)) & 511 for j in range(6)])) <= 2:
            res.append(dy)
    return res


@cache
def known_direction(k, level):
    return class_vector(places(2)[0], k, level) & 511


def offsets(nonstandard, level):
    # A doubled support uses 2W modulo eight instead of W modulo four.
    values = []
    for k in (7, 2):
        v = 0
        for place, multiplicity in nonstandard:
            if (multiplicity // (1 << (level - 1))) % 2:
                v ^= class_vector(place, k, level)
        values.append(v)
    return values


def first_sieve(divisor):
    extra = [(place, m) for place, m in divisor if place[0] > 2]
    if not extra:
        if all(possible(divisor, level, 0, 0) == [0] for level in (1, 2)):
            return "standard isolated"
        return "standard higher test"
    first = possible(divisor, 1, *offsets(extra, 1))
    if not first:
        return "excluded modulo four"
    if first == [0] and all(m % 2 == 0 for _, m in extra):
        if not possible(divisor, 2, *offsets(extra, 2)):
            return "excluded modulo eight"
    return "nonstandard higher test"
