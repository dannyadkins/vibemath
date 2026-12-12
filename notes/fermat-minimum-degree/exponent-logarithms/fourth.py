"""One additional condition from the logarithm of the rational sixth-root pair."""

from functools import lru_cache
from flint import nmod_mat, nmod_poly


@lru_cache(None)
def standard_pair(p, r):
    # X=1/(1-(r+1)s), s^2-s+1=0. Sum the two X^m, then remove
    # the quadratic interpolation of the primitive at the three cusps.
    b = pow(1 + r + r * r, -1, p)
    a = (1 - r) * b % p
    power = [2, a]
    for m in range(2, p - 1):
        power.append((a * power[-1] - b * power[-2]) % p)
    u = -pow(r, -1, p) % p
    w2 = (power[2] - power[1]) * pow(u * u - u, -1, p) % p
    w1 = (power[1] - u * w2) % p
    weights = [
        (power[m] - w1 - w2 * pow(u, m, p)) * pow(m, -1, p) % p for m in range(1, p - 1)
    ]
    g = (p - 1) // 2
    indices = [i for i in range(1, p) if i + r * i % p < p]
    V = nmod_mat([[pow(i, k, p) for k in range(-1, g - 1)] for i in indices], p)
    X = nmod_poly([0, 1], p)
    rows = []
    for i in indices:
        j = r * i % p
        H = (X - 1) ** (i - 1) * (X - u) ** (j - 1) * X ** (p - 1 - i - j)
        assert H.degree() == p - 3
        rows.append([sum(int(H[k]) * w for k, w in enumerate(weights)) % p])
    values = [int(z[0]) for z in (V.inv() * nmod_mat(rows, p)).tolist()]
    assert not any(values[:3])
    return values[3], values[4]


def constraints(p, r, rows, extra):
    if not extra:
        return rows[:3]
    a, b = standard_pair(p, r)
    if a == 0:
        return rows[:3] + [[0] * len(rows[0])]
    return rows[:3] + [
        [(a * int(y) - b * int(x)) % p for x, y in zip(rows[3], rows[4])]
    ]
