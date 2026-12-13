"""Vary the homotopy and monomial differentiation, retaining the cup product and seeds."""

from itertools import permutations, product
from collections import Counter
import cech as c
import motion as o
from functools import lru_cache


def ht(a, w, offset=0):
    hom = Counter()
    co = Counter()
    for (z, r, m, v, ex), value in a.items():
        ds = c.degrees(w, z - offset, r)
        projected = [v]
        for i in order:
            bit = 1 << i
            low = ex[i] >= 0
            high = ex[i] <= ds[i]
            if m & bit:
                if not (low or high):
                    continue
                choose_high = not low or (high and not ((mask >> i) & 1))
                orientation = (-1) ** bin(m & (bit - 1)).count("1")
                for base in projected:
                    key = (z, r, m ^ bit, base + (bit if choose_high else 0), ex)
                    hom[key] += value * orientation * (1 if choose_high else -1)
                break
            if not (low and high) or ((v ^ mask) & bit):
                break
            projected.extend([a ^ bit for a in projected])
        else:
            co[z, r, m, ex] += value
    return c.clean(hom), c.clean(co)


@lru_cache(None)
def derivative(n, odd, degree, i):
    # n can be negative on an overlap. The connection term at infinity
    # changes n to n-degree on the finite trivialization.
    t = n - degree
    if not odd:
        return [(n - 1, t)]
    return [(n - 1, t), (n + 1, c.params[i] * (t + 1)), (n + 3, t + 2)]


@lru_cache(None)
def wp(n, odd, i):
    if not odd:
        return [(n, 1)]
    return [(n, 1), (n + 2, c.params[i]), (n + 4, 1)]


def diff(a, w, p, q):
    out = Counter()
    for (z, b, edge, chart, ex), coef in a.items():
        for i, j, sg in [(p, q, 1), (q, p, -1)]:
            for theta in c.theta:
                scale = sg * coef * (theta[i] - ((chart >> i) & 1))
                if scale == 0:
                    continue
                dx = wp(ex[i] - 1, (b >> i) & 1, i)
                dy = derivative(
                    ex[j], (b >> j) & 1, c.signs[j] * w * ((chart >> j) & 1), j
                )
                for (xi, vi), (xj, vj) in product(dx, dy):
                    new = list(ex)
                    new[i], new[j] = xi, xj
                    power = tuple(x + y for x, y in zip(new, theta))
                    out[0, b ^ (1 << i) ^ (1 << j), edge, chart, power] += (
                        scale * vi * vj
                    )
    if w:
        out.update(c.scaled(c.mul(o.correction(p, q), a), w))
    result = c.clean(out)
    assert o.valid1(result, w)
    return result


def exercise():
    c.split = o.split = ht
    o.differentiate = diff
    o.correction.cache_clear()
    basis = [c.tangent(i) for i in range(4)]
    assert c.quadrics(basis) == [
        [[[0, 2], [-2, 0]], [[0, 0], [2, -2]]],
        [[[-2, 0], [2, 0]], [[2, 0], [4, 2]]],
    ]
    a, b, y, z = [c.combine(t, p) for t, p in zip(basis, c.cases[0])]
    for s, t in [(1, 1), (-3, 2)]:
        x = c.add(c.scaled(a, s), c.scaled(b, t))
        ob = o.sigma(x, c.add(y, z), 0, 3)
        assert ob == {
            (0, 12, 12, (0, 0, -1, -1)): -2 * s,
            (0, 3, 3, (-1, -1, 0, 0)): -16 * t,
        }
    print(order, mask, "cup matrices, upper and lower symbol coefficients agree")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for j, order in enumerate(permutations(range(4))):
        mask = (j * 7 + 3) % 16
        exercise()
