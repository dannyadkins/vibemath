"""Enumerate quotient divisors over the binary field and compare power signatures."""

from power_classes import targets, data
from flint import fq_default_ctx, fq_default_poly_ctx
from math import gcd
from itertools import product


def line(q, j, p):
    K = fq_default_ctx(q, j)
    R = fq_default_poly_ctx(K)
    x = R.gen()
    m = pow(p, -1, q ** (6 * j) - 1)

    def points():
        for t in product(range(q), repeat=j):
            u = K(list(t))
            if u == 0:
                continue
            yield (K(0), u, u)

    for pt in points():
        u = pt[1]
        if any(str(u ** (q**i)) <= str(u) for i in range(1, j)):
            continue
        mod = x**3 + R([u]) * x - R([u])
        a = x.pow_mod(m, mod)
        b = x.pow_mod((-m) % (q ** (6 * j) - 1), mod)
        s = 3 * a[0] - 2 * u * a[2]
        c = u**m
        b = (3 * b[0] - 2 * u * b[2]) * c
        yield s, b, c


def hard(q, j, p):
    K = fq_default_ctx(q, j)
    R = fq_default_poly_ctx(K)
    # construct full Newton equation
    from math import factorial

    fl = []
    for b in range(p // 2 + 1):
        for c in range((p - 2 * b) // 3 + 1):
            a = p - 2 * b - 3 * c
            cf = (
                (-1) ** b
                * p
                * factorial(a + b + c - 1)
                // (factorial(a) * factorial(b) * factorial(c))
                % q
            )
            if cf:
                fl.append((a, b, c, cf))

    def rep(x):
        return all(str(x ** (q**i)) > str(x) for i in range(1, j))

    for tt in product(range(q), repeat=j):
        u = K(list(tt))
        if (
            u != 0
            and rep(u)
            and sum(cf * u ** (b + c) for a, b, c, cf in fl if not a) == 0
        ):
            yield K(0), u, u
        if all(str(u ** (q**i)) >= str(u) for i in range(1, j)):
            f = R(
                [
                    sum((cf * u**b for a, b, c, cf in fl if c == n), K(0))
                    for n in range(p // 3 + 1)
                ]
            )
            assert not f.is_zero()
            for c, m in f.roots():
                if all(
                    (str(u ** (q**i)), str(c ** (q**i))) > (str(u), str(c))
                    for i in range(1, j)
                ):
                    yield K(1), u, c


def solve2(p, q, limit):
    T = targets(p, q)
    f, F, z, C, W, non = data(p, q)
    g = (p - 1) // 2
    M = (q**f - 1) // p
    eta = [z**i + z ** (-i) for i in range(1, g + 1)]
    D = {z**i: i for i in range(p)}
    idx = []
    for i in range(1, g + 1):
        if all(
            (i - j * pow(q, k, p)) % p and (i + j * pow(q, k, p)) % p
            for j in idx
            for k in range(f)
        ):
            idx.append(i)
    print("orbits", idx, flush=True)

    # ratio vectors normalized by index 1, recover first entry by Frobenius
    def back(vec):
        v0 = vec[min(q % p, p - q % p) - 1] * pow(q - 1, -1, p) % p
        return tuple((vec[i - 1] + v0) % p for i in idx)

    T = {k: back(v) for k, v in T.items()}
    G = [set() for i in range(limit + 1)]
    G[0].add((0,) * len(idx))

    def step(j, v):
        for k in range(j, limit + 1):
            G[k].update(tuple((a + b) % p for a, b in zip(v, x)) for x in G[k - j])

    step(1, back(C))
    step(1, back(W))
    partial = []
    counts = [0]
    assert (
        limit == ((p - 1) // 6 - 1 - (p % 6 == 1))
        and len(T) == {31: 11, 47: 57, 73: 150, 89: 60, 127: 1331}[p]
    )
    for j in range(1, limit + 1):
        points = line if gcd(q ** (6 * j) - 1, p) == 1 else hard
        K = fq_default_ctx(q, j)
        R = fq_default_poly_ctx(K)
        num = 0
        for s, b, c in points(q, j, p):
            num += 1
            v = s**3 * c + b**3
            w = s * b * c
            u = c**2
            pol = [-2 * v + (s * b) ** 2 + 4 * w - u, v - 5 * w + 3 * u, w - 3 * u, u]
            H = R([1])
            for k in range(j):
                H *= R(pol)
                pol = [v**q for v in pol]
            co = [int(H[i]) for i in range(H.degree() + 1)]
            h = fq_default_poly_ctx(F)(co)
            vals = [h(eta[i - 1]) for i in idx]
            v = tuple(None if u == 0 else D[u**M] for u in vals)
            if None in v:
                partial.append((j, v))
            else:
                step(j, v)
        if points == line:
            assert (
                sum(i * v for i, v in enumerate(counts + [num]) if i and j % i == 0)
                == q**j - 1
            )
        counts.append(num)
        print(j, num, len(G[j]), flush=True)
    if p == 47:
        assert not partial and f == 23
        kept = {k for k, v in T.items() if v in G[k[-1]]}
        assert len(kept) == 22
        return kept
    assert not any(v in G[k[-1]] for k, v in T.items())
    assert (
        not partial
        if p == 31
        else (
            len(partial) == (9 if p == 127 else 4)
            and all(j == f and v.count(None) == 1 for j, v in partial)
        )
    )
    # A zero digit can only come from a nonstandard cusp triple,
    # hence a place of degree f. Repeat to include multiple copies.
    assert 3 * f > limit
    groups = partial[:]
    if 2 * f <= limit:
        for j, u in partial:
            for k, v in partial:
                groups.append(
                    (
                        j + k,
                        tuple(
                            None if a is None or b is None else (a + b) % p
                            for a, b in zip(u, v)
                        ),
                    )
                )
    for j, par in groups:
        keep = [i for i, a in enumerate(par) if a is not None]
        for k in range(j, limit + 1):
            allowed = {tuple(x[i] for i in keep) for x in G[k - j]}
            assert all(
                tuple((v[i] - par[i]) % p for i in keep) not in allowed
                for tag, v in T.items()
                if tag[-1] == k
            )
    print(
        p,
        len(T),
        "patterns eliminated, including",
        len(partial),
        "partially defined signatures.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    solve2(31, 2, 3)
    solve2(73, 2, 10)
    solve2(89, 2, 13)
    solve2(127, 2, 19)
