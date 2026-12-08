"""Replay the degree-eleven lower bound and the degree-twelve positive control."""

from collections import Counter
from functools import cache
import numpy as np
from flint import fmpz_poly, nmod_poly
from hermitian import JetRing
from residue_disks import (
    divisors,
    first_sieve,
    known_direction,
    offsets,
    places,
    possible,
)
from formal_logs import C0, C1, C2, T, allv, linear, mat, rank_at_most_two, shape
from quartic_centers import CUBICS, origins, log_direction


def pack(a):
    return sum((int(v) % 2) << i for i, v in enumerate(a))


@cache
def bits(a, d):
    return np.array([(a >> i) & 1 for i in range(d)], dtype=np.int64)


def binary_lifts(columns):
    # Enumerate every preimage, including all lifts in a dependent direction.
    table = {}
    for i in range(1 << len(columns)):
        val = 0
        for j, c in enumerate(columns):
            if i >> j & 1:
                val ^= c
        table.setdefault(val, []).append(i)
    return table


def higher_test(divisor, depth, h, mixed, seeds):
    d = sum(p[0] * m for p, m in divisor)
    mod = 1 << h
    ks = (7,) if mixed else (7, 2)
    refs = origins(h) if mixed else ({}, {})
    polys = shape(divisor, ks, h, depth, refs[0])
    off = np.zeros(18, dtype=np.int64)
    if mixed:
        z = []
        for p, m in divisor:
            if p in CUBICS:
                assert m == 1
                # Signed monic coefficient of the second origin relative to the first.
                z.extend((a - b) // 2 for a, b in zip(refs[0][p], refs[1][p]))
            else:
                z.extend([0] * (p[0] * m))
        off[9:] = linear(allv(np.array(z), polys, ks, mod)[0], mod)[9:]

    def values(z):
        v = allv(z, polys, ks, mod)
        return (linear(v[0], mod) - off) % mod, v[-1]

    def valid(z, m):
        f, v = values(z)
        return not np.any(f % m) and (
            mixed or rank_at_most_two(mat(v, 2), m, known_direction(2, 2))
        )

    cur = [bits(z, d) for z in seeds if valid(bits(z, d), 2)]
    if not cur:
        return
    # At s>=h+1 all nonlinear terms vanish at h bits.
    linear_polys = shape(divisor, (7,), h, h + 1, refs[0])
    cols = [
        pack(linear(allv(bits(1 << i, d), linear_polys, (7,), 2)[0], 2))
        for i in range(d)
    ]
    lookup = binary_lifts(cols)
    for b in range(1, h):
        step = 1 << b
        nxt = []
        for z in cur:
            f, _ = values(z)
            assert not np.any(f % step)
            for delta in lookup.get(pack(f // step), ()):
                zz = z + step * bits(delta, d)
                # Check the full residual again, also on the mixed disks.
                if valid(zz, 2 * step):
                    nxt.append(zz)
        if not nxt:
            return
        cur = nxt
    raise AssertionError(f"Unexcluded lift of {divisor} at depth {depth}: {cur[0]}")


def witness():
    x = fmpz_poly([0, 1])
    residual, rem = divmod(
        (1 + x) ** 19 - x**19 - 1, 19 * x * (1 + x) * (x * x + x + 1) ** 2
    )
    assert not rem and residual.degree() == 12
    assert [(g.degree(), e) for g, e in residual.factor()[1]] == [(12, 1)]
    D = tuple((p, 1) for p in places(4) if p[1][0] ^ p[1][1] ^ 1 == 0)
    assert len(D) == 3
    r = JetRing(4, 4, 1)

    def evaluate(f, t):
        s = r.zero
        for c in reversed(f.coeffs()):
            s = r.add(r.mul(s, t), (nmod_poly([int(c)], 4),) + r.zero[1:])
        return s

    tangent = 0
    for j, ((_, (a, _, _)), _) in enumerate(D):
        t = r.teich(a)
        u = r.sub(
            t,
            r.mul(
                evaluate(residual, t),
                r.pow(evaluate(residual.derivative(), t), r.exp - 1),
            ),
        )
        assert evaluate(residual, u) == r.zero
        ds = r.sub(u, t)
        assert all(int(c[0]) % 2 == 0 for c in ds)
        tangent |= sum((int(c[0]) // 2) << i for i, c in enumerate(ds)) << (4 * j)
    assert possible(D, 1, *offsets(D, 1)) == [tangent] == [780]
    print(
        "Degree-twelve orbit retained at its unique mod-four tangent:",
        tangent,
        flush=True,
    )


def verify():
    directions = tuple(known_direction(k, l) for k in (7, 2) for l in (1, 2))
    assert directions == (350, 262, 243, 444)
    assert tuple(places(3)) == CUBICS
    print(
        "Congruence directions",
        directions,
        "quartic logarithm",
        log_direction(),
        flush=True,
    )
    witness()
    counts = Counter()
    for D in divisors(11):
        label = first_sieve(D)
        counts[label] += 1
        if label == "standard higher test":
            assert all(p in (C0, C1, C2, T) for p, m in D)
            for depth in range(1, 9):
                seeds = [z for z in possible(D, min(depth, 2), 0, 0) if z]
                if seeds:
                    higher_test(D, depth, 7, False, seeds)
        if label == "nonstandard higher test":
            assert tuple((p, m) for p, m in D if p[0] > 2) == tuple(
                (p, 1) for p in CUBICS
            )
            higher_test(D, 1, 9, True, range(1 << 11))
    assert sum(counts.values()) == 4095
    assert counts == {
        "standard isolated": 162,
        "standard higher test": 41,
        "excluded modulo four": 3733,
        "excluded modulo eight": 125,
        "nonstandard higher test": 34,
    }
    print("Degree-eleven disks:", dict(counts), flush=True)
    print("All higher tests excluded additional lifts.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    verify()
