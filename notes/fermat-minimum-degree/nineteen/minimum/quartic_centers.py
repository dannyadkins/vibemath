"""The rational logarithm line and the two choices of local cubic centers."""

from functools import cache
from pathlib import Path
import sys
from flint import nmod_poly
from hermitian import JetRing

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from quartic_log import O, P, derivatives, divmodp, residual


@cache
def log_direction():
    # 11 hyperplanes minus 41 O leaves a degree-three residual divisor.
    M = 2**18
    terms = 40
    u, s, t = residual(9, 2, 18)
    sums = [2, -s]
    for j in range(2, terms + 1):
        sums.append((-s * sums[-1] - t * sums[-2]) % M)
    fo = derivatives(O, 2, M, terms)
    fp = derivatives(P, 2, M, terms)
    log = [
        sum(
            divmodp(fo[i][j - 1] * pow(u, j, M) + fp[i][j - 1] * sums[j], j, 2, 2**11)
            for j in range(1, terms + 1)
        )
        % (2**11)
        for i in range(3)
    ]
    assert all(a % 4 == 0 for a in log)
    direction = tuple(a // 4 for a in log)
    assert direction == (232, 207, 362)
    return direction


def integer(r, c):
    return (nmod_poly([c], r.m),) + r.zero[1:]


def digits(b, mod):
    return tuple(int(g[0]) % mod for g in b)


def image(r, x, y):
    out = []
    for a, b, c in ((0, 6, 10), (1, 13, 2), (3, 8, 5)):
        out.append(
            r.add(
                *(r.mul(r.pow(x, i), r.pow(y, j)) for i, j in ((a, b), (b, c), (c, a)))
            )
        )
    pivot = next(i for i in (2, 1, 0) if r.at(out[i], 0))
    inv = r.pow(out[pivot], r.exp - 1)
    return tuple(r.mul(z, inv) for z in out)


CUBICS = ((3, (2, 7, 1)), (3, (3, 4, 1)))


@cache
def origins(h):
    mod = 1 << (h + 3)
    r = JetRing(3, mod, 1)
    roots = []
    for t in (1, 0):
        for _ in range(h + 3):
            t = (t - (5 * t * t + 3 * t + 2) * pow(10 * t + 3, -1, mod)) % mod
        assert (5 * t * t + 3 * t + 2) % mod == 0
        roots.append(t)
    targets = [(-1 - roots[0]) % mod, -pow(1 + roots[1], -1, mod) % mod]
    result = []
    for swap in (False, True):
        centers = {}
        for k, p in enumerate(CUBICS):
            tag = k ^ swap
            x = r.const(p[1][0])
            which = (2, 1)[tag]
            for j in range(1, h + 3):
                step = 1 << j
                matches = []
                for i in range(8):
                    xx = r.add(x, r.mul(integer(r, step), r.const(i)))
                    yy = r.pow(r.neg(r.add(r.one, r.pow(xx, 19))), pow(19, -1, r.exp))
                    projected = image(r, yy, xx) if swap else image(r, xx, yy)
                    if digits(projected[which], 2 * step) == (
                        targets[tag] % (2 * step),
                        0,
                        0,
                    ):
                        matches.append(xx)
                assert len(matches) == 1
                x = matches[0]
            centers[p] = digits(x, mod)
        result.append(centers)
    return result
