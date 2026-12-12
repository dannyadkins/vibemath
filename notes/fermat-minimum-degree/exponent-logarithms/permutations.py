"""Specialization rigidity for cyclic permutations, swaps and pairs of symmetric divisors."""

from fourth import constraints
from certificate import block, wild, orbit_polynomials, regular
from flint import nmod_mat, nmod_poly
from itertools import product
from functools import lru_cache


FOURTH = {71, 107}


@lru_cache(None)
def base(p, d):
    return [
        list(map(int, row))
        for r in range(1, p - 1)
        if wild(p, r)
        for row in block(p, r, [d, d, d], d // 2, p in FOURTH)
    ]


def tblock(p, r, h, cap):
    # Hasse coefficients over the product of residue fields, with the same
    # order of rows as the linear conditions of the standard test.
    g = (p - 1) // 2
    ix = [i for i in range(1, p) if i + r * i % p < p]
    V = nmod_mat([[pow(i, k, p) for k in range(-1, g - 1)] for i in ix], p)
    X = nmod_poly([0, 1], p)
    a = X.pow_mod(p, h)
    gcd, b, _ = (1 - a).xgcd(h)
    assert gcd == 1
    alpha = (-a * b) % h
    rows = []
    for i in ix:
        j = r * i % p
        cs = pow(r, -j, p) * pow(r + 1, i + j, p) % p
        v = (X**i * (1 - X) ** j * cs * b) % h
        row = []
        for l in range(cap):
            row += [int(v[z]) for z in range(h.degree())]
            v = (v * (i - 1 + j * alpha - l) * pow(l + 1, -1, p)) % h
        rows.append(row)
    return constraints(p, r, (V.inv() * nmod_mat(rows, p)).tolist(), p in FOURTH)


def check(p):
    d = p - (6 if p % 6 == 5 else 8)
    assert regular(p)
    blocks = orbit_polynomials(p)
    assert all(h.degree() % 6 == 0 for h in blocks)
    wilds = [r for r in range(1, p - 1) if wild(p, r)]
    A = base(p, d)
    T = []
    for h in blocks:
        cap = d // h.degree()
        T.append([list(map(int, row)) for r in wilds for row in tblock(p, r, h, cap)])
    tests = 0
    for mult in product(*(range(1 + d // h.degree()) for h in blocks)):
        ns = [m * h.degree() for m, h in zip(mult, blocks)]
        n = sum(ns)
        if not 0 < n <= d:
            continue
        c = d - n
        aux = [sum([t[k][:v] for t, v in zip(T, ns)], []) for k in range(len(A))]

        def test(mx, tag):
            m = nmod_mat(mx, p)
            rank = m.rank()
            assert rank == m.ncols(), (p, mult, tag, c, m.ncols(), rank)

        def tor(k, h):
            return aux[k] + A[k][3 * d : 3 * d + 2 * h]

        for low, high in [(0, c // 2), (c // 2 + 1, c)]:
            if low > high:
                continue
            tau = [
                [(row[i] - row[d + i]) % p for i in range(high)]
                + [(row[d + i] - row[2 * d + i]) % p for i in range(min(high, c - low))]
                + tor(k, (c - low) // 2)
                for k, row in enumerate(A)
            ]
            test(tau, "cycle")
        # After the cycle test the three cusp counts must agree.
        allpts = [
            sum([row[l * d : l * d + c // 3] for l in range(3)], []) + tor(k, c // 2)
            for k, row in enumerate(A)
        ]
        test(allpts, "swap")
        # A large digit can occur at only one cusp. Compare it with its
        # cyclic translate, allowing independent scalars for every higher term.
        for m in range((p + 1) // 2, c + 1):
            ext = [
                (i, j)
                for j in range(1, m // (p - m) + 1)
                for i in range(1, m - j * (p - m) + 1)
            ]
            sys = []
            for k, row in enumerate(A):
                x = lambda i: row[i - 1]
                y = lambda i: row[d + i - 1]
                z = lambda i: row[2 * d + i - 1]
                r = wilds[k // (4 if p in FOURTH else 3)]
                # Y cyclic order (b,c,i) where i=current first exponent. c/b=-(1+r)/r.
                rp = (-1 - pow(r, -1, p)) % p
                sys.append(
                    [(x(i) - y(i)) % p for i in range(1, m + 1)]
                    + [(y(i) - z(i)) % p for i in range(1, c - m + 1)]
                    + tor(k, (c - m) // 2)
                    + [
                        (x(i) * pow(r * i, j, p) - y(i) * pow(rp * i, j, p)) % p
                        for i, j in ext
                    ]
                )
            mat = nmod_mat(sys, p)
            assert (
                mat.rank() == 1 + nmod_mat([v[: m - 1] + v[m:] for v in sys], p).rank()
            ), (p, mult, c, m)
        tests += 1
    print(p, "nonempty multiplicity patterns", tests, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in [17, 31, 41, 43, 47, 53, 61, 71, 73, 89, 107]:
        check(p)
