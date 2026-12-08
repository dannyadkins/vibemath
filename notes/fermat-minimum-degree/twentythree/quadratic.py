"""Riemann–Roch and formal logarithm certificate for quadratic points on F_23."""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "nineteen" / "minimum"))
from hermitian import JetRing
from flint import nmod_poly
from local17 import field, chart, PERMS
from verify17 import basis


def section_basis(N):
    return [
        (j, e, i)
        for j in range(23)
        for e in (0, 1)
        for i in range(1 + (2 * N - 4 * j + 23 * (3 * j // 23) - 23 * e) // 46)
    ]


def local(N, M):
    """Expand the generators at the quadratic place in the parameter t²-t+1."""
    r = JetRing(2, M, N)
    w = r.const(2)
    t0 = r.add(r.one, w)
    param = r.t if N > 1 else r.zero
    t = t0
    for _ in range(N.bit_length() + 2):
        delta = r.sub(r.add(r.sub(r.pow(t, 2), t), r.one), param)
        if delta == r.zero:
            break
        deriv = r.sub(r.add(t, t), r.one)
        t = r.sub(t, r.mul(delta, r.pow(deriv, r.exp - 1)))
    assert r.add(r.sub(r.pow(t, 2), t), r.one) == param
    omt = r.sub(r.one, t)
    v = r.pow(r.mul(t, r.pow(omt, 3)), pow(23, -1, r.exp))
    assert r.at(v, 0) == 2
    ci = [r.one, r.pow(omt, r.exp - 1)]
    ci.append(r.pow(ci[1], 2))
    vs = [r.one]
    for j in range(1, 23):
        vs.append(r.mul(vs[-1], v))
    small = {
        (j, e): r.mul(r.mul(vs[j], ci[3 * j // 23]), t if e else r.one)
        for j in range(23)
        for e in (0, 1)
    }
    return r, t, small


def kernel(N):
    """Find binary sections annihilating the first N coefficients at the place."""
    b = section_basis(N)
    r, t, small = local(N, 2)
    mask = (1 << (2 * N)) - 1
    packed = {
        ix: sum(r.at(v, j) << (2 * j) for j in range(N)) for ix, v in small.items()
    }
    piv = {}
    ker = []
    for idx, (j, e, i) in enumerate(b):
        col = packed[j, e] << (2 * i) & mask
        rep = 1 << idx
        while col and col.bit_length() in piv:
            a, v = piv[col.bit_length()]
            col ^= a
            rep ^= v
        if col:
            piv[col.bit_length()] = col, rep
        else:
            ker.append(rep)
    return [[t for i, t in enumerate(b) if v >> i & 1] for v in ker]


def direction(N, terms, lev):
    """Compute the Serre-dual residues of the section at precision 2 or 4."""
    L = N * 2 ** (lev - 1)
    m = 2 ** (lev + 1)
    r, t, small = local(2 * L, m)
    group = {}
    for j, e, i in terms:
        group.setdefault((j, e), []).append(i)
    f = r.zero
    for ix, indices in group.items():
        z = [0] * (max(indices) + 1)
        for i in indices:
            z[i] = 1
        f = r.add(f, tuple(nmod_poly(z, m).mul_low(a, 2 * L) for a in small[ix]))
    g = r.pow(f, 2 ** (lev - 1))
    assert all(int(a) % (m // 2) == 0 for part in g for a in part.coeffs()[:L])
    rr = JetRing(2, 2, L)
    unit = rr.convert(g, L, 1)
    err = rr.convert(g, 0, m // 2)
    assert rr.at(unit, 0)
    pol = rr.mul(err, rr.pow(unit, rr.exp - 1))
    t = rr.convert(t, 0, 1)
    x = rr.pow(t, pow(23, -1, rr.exp))
    y = rr.pow(rr.sub(t, rr.one), pow(23, -1, rr.exp))
    wts = [
        (i, j, 23 - i - j)
        for i in range(1, 22)
        for j in range(1, 23 - i)
        if j == 3 * i % 23
    ]
    ff = field(2)
    out = 0
    for k, (i, j, _) in enumerate(wts):
        f = rr.mul(rr.pow(x, (i - 23) % rr.exp), rr.pow(y, (j - 23) % rr.exp))
        out |= ff.traces[rr.at(rr.mul(f, pol), L - 1)] << k
    return out



def check():
    K = kernel(667)
    assert len(K) == 1
    W = direction(667, K[0], 2)
    assert W == 1789
    assert direction(667, K[0], 1) == 1399
    cusps = ((1, (0, 1, 1)), (1, (1, 0, 1)), (1, (1, 1, 0)), (2, (2, 3, 1)))
    w = [
        (i, j, 23 - i - j)
        for i in range(1, 22)
        for j in range(1, 23 - i)
        if j == 3 * i % 23
    ]
    for mult in product(range(3), range(3), range(3), range(2)):
        if sum(mult) + mult[-1] != 2:
            continue
        D = [(p, m) for p, m in zip(cusps, mult) if m]
        for shallow in (True, False):
            for delta in range(1, 4):
                rows = [0] * 6
                bit = 0
                for (n, P), m in D:
                    r = JetRing(n, 2, 2 * m)
                    f = field(n)
                    a, b, c = chart(P)
                    x = r.add(r.const(P[a]), r.t)
                    y = r.pow(r.add(r.one, r.pow(x, 23)), pow(23, -1, r.exp))
                    z = [(delta >> (bit + n * j)) % (1 << n) for j in range(m)]
                    bit += n * m
                    for s, perm in enumerate(PERMS):
                        for i, weight in enumerate(w):
                            form = r.mul(
                                r.pow(x, weight[perm.index(a)] - 1),
                                r.pow(y, (weight[perm.index(b)] - 23) % r.exp),
                            )
                            t = 0
                            for j, u in enumerate(z, 1):
                                t ^= f.product(r.at(form, j - 1), u)
                                if shallow:
                                    t ^= f.product(r.at(form, 2 * j - 1), f.power(u, 2))
                            rows[s] ^= f.traces[t] << i
                assert len(basis([W] + rows)) >= 3, (D, shallow, delta)
    print(
        "Exponent 23: 7 quadratic disks, two depths, 3 primitive digits each, all 42 tests pass."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    check()
