"""Additional conditions from the standard pair, a deep local class and second descent."""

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
    return tuple(values)


def constraints(p, r, rows, width):
    if width == 3:
        return rows[:3]
    assert width in (4, 5, 6)
    a, b = standard_pair(p, r)[3:5]
    if a == 0:
        return rows[:3] + [[0] * len(rows[0]) for _ in range(width - 3)]
    result = rows[:3] + [
        [(a * int(y) - b * int(x)) % p for x, y in zip(rows[3], rows[4])]
    ]
    if width >= 5:
        v = adjusted(p, r)
        if v is None:
            return result + [[0] * len(rows[0]) for _ in range(width - 4)]
        D, G = v

        # Remove the deep local direction and the global pair normalized
        # at k=4. Row index i in this array corresponds to k=i-1.
        def clean(i):
            return [
                (int(z) - D[i] * int(x) - G[i] * (int(y) - D[5] * int(x))) % p
                for z, x, y in zip(rows[i], rows[3], rows[5])
            ]

        result.append(clean(6))
        if width == 6:
            result.append([(y - G[6] * x) % p for x, y in zip(clean(7), clean(8))])
    return result


@lru_cache(None)
def deep(p, r):
    assert (p - 1) // 2 > 14
    u = pow(r, r, p * p) * pow(1 + r, -r - 1, p * p) % (p * p)
    q = (pow(u, p - 1, p * p) - 1) // p
    g = (p - 1) // 2
    sign = pow(2 * r * q * pow(r + 1, -3, p), g, p)
    assert sign in (1, p - 1)
    ix = [i for i in range(1, p) if i + r * i % p < p]
    V = nmod_mat([[pow(i, k, p) for k in range(-1, g - 1)] for i in ix], p)
    x = nmod_poly([0, 1], p)
    H = nmod_poly(
        [1] + [(-1) ** (i - 1) * pow(i * q, -1, p) % p for i in range(1, p)], p
    )
    root = (H**g).truncate(p)
    vec = []
    for i in ix:
        J = int(((1 + x) ** (i - 1) * root)[p - 1])
        vec.append([pow(i, g - 1, p) * (1 - sign * J) % p])
    D = [int(a[0]) for a in (V.inv() * nmod_mat(vec, p)).tolist()]
    if not D[3]:
        return None
    D = [v * pow(D[3], -1, p) % p for v in D]
    assert not any(D[:3])
    return tuple(D)


@lru_cache(None)
def adjusted(p, r):
    D = deep(p, r)
    if D is None:
        return None
    G = standard_pair(p, r)
    G = [(a - b * G[3]) % p for a, b in zip(G, D)]
    assert not any(G[:5])
    if not G[5]:
        return None
    G = [a * pow(G[5], -1, p) % p for a in G]
    assert G[6] == D[4]
    return tuple(D), tuple(G)
