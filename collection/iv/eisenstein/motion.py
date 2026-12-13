from cech import *


def plain(t):
    return {k: v for k, v in t.items() if not k[0]}


def times(a):
    return theta_times({(1, r, m, l, u): v for (z, r, m, l, u), v in a.items()})


def divide(a):
    t = defaultdict(int, a)
    out = {}
    top = max((sum(k[-1]) for k in a), default=0) - 3
    while True:
        t = defaultdict(int, clean(t))
        if not t:
            break
        d = min(sum(k[-1]) for k in t)
        assert d <= top, (d, top, len(t), list(t.items())[:3])
        layer = {k: v for k, v in t.items() if sum(k[-1]) == d}
        out.update(layer)
        for k, v in times(layer).items():
            t[k] -= v
    assert times(out) == a
    return out


def valid1(t, w, k=1):
    for (z, r, m, l, u), c in t.items():
        assert not z
        for i, (d, v) in enumerate(zip(degrees(w, -k, r), u)):
            if (m >> i) & 1:
                continue
            assert v <= d if (l >> i) & 1 else v >= 0, (z, r, m, l, u, i, d)
    return True


def lift1(a, w):
    assert valid1(a, w)
    b = divide(delta(a))
    assert valid1(b, w, 0)
    v, res = split(b, w)
    if res:
        return None, res
    h, rest = split(add(a, minus(times(v))), w, 1)
    assert not rest, rest
    assert add(delta(h), times(v)) == a
    assert valid1(h, w)
    return h, {}


# Cech 1-cocycle for differentiating transitions of Hom bundle with symbol
# (partial_p theta)partial_q-(partial_q theta)partial_p.
def cocycle(p, q):
    t = defaultdict(int)
    for i, j, s in ((p, q, 1), (q, p, -1)):
        for l in range(16):
            if l >> j & 1:
                continue
            for e in theta:
                u = tuple(v - (h == i or h == j) for h, v in enumerate(e))
                t[0, (1 << i) | (1 << j), 1 << j, l, u] -= (
                    s * signs[j] * (e[i] - (l >> i & 1))
                )
    return clean(t)


@lru_cache(None)
def correction(p, q):
    c = cocycle(p, q)
    h, rest = lift1(minus(c), 0)
    assert not rest, rest
    return h


def differentiate(a, w, p, q):
    assert valid1(a, w, 0)
    out = defaultdict(int)
    for (z, r, m, l, v), c in a.items():
        for i, j, s in ((p, q, 1), (q, p, -1)):
            # F_j(t)=1+params[j]t^2+t^4, derivative of t^n w^r is
            # w*t^(n-1) n w^r + r*t^(n-1)*tF'/2.
            for e in theta:
                coef = s * c * (e[i] - (l >> i & 1))
                if not coef:
                    continue
                u = [e[h] + v[h] - (h == i or h == j) for h in range(4)]
                n = v[j] - w * signs[j] * (l >> j & 1)
                rm = (1 << i) | (1 << j)
                for shifts, f in branches(r & rm, params):
                    a1 = n + shifts[j] // 2
                    if not a1:
                        continue
                    out[0, r ^ rm, m, l, tuple(x + y for x, y in zip(u, shifts))] += (
                        coef * f * a1
                    )
    if w:
        out = add(out, scaled(mul(correction(p, q), a), w))
    out = clean(out)
    assert valid1(out, w)
    return out


def sigma(x, y, p, q):
    # D1 and D2 use d a=a^2. Lift a differential operator by B of degree zero.
    l, ob = primitive(mul(x, y), 0)
    assert not ob, ob
    m, ob = primitive(mul(y, x), 0)
    assert not ob, ob
    x, y, l, m = map(plain, (x, y, l, m))
    h, r = lift1(minus(differentiate(x, 1, p, q)), 1)
    assert not r, r
    k, r = lift1(minus(differentiate(y, -1, p, q)), -1)
    assert not r, r
    a = add(mul(x, k), minus(mul(h, y)), minus(differentiate(l, 0, p, q)))
    b = add(mul(y, h), minus(mul(k, x)), minus(differentiate(m, 0, p, q)))
    _, r = lift1(a, 0)
    _, t = lift1(b, 0)
    assert r == minus(t), (r, t)
    return r
