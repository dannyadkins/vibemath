"""Check the relative filling calculation on products of tripod fans, intervals
and parameter cubes. Coefficients are generated from incident maximal
lattices. There are no dependencies outside the Python standard library.
"""

if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")

from itertools import product, permutations, combinations


def addto(x, y, s=1):
    for k, b in y.items():
        z = (x.get(k, 0) + s * b) % prime
        if z:
            x[k] = z
        elif k in x:
            del x[k]


def insert(B, a):
    w = a.copy()
    while w:
        i = max(w)
        if i not in B:
            t = pow(w[i], prime - 2, prime)
            B[i] = {j: (x * t) % prime for j, x in w.items()}
            return
        addto(w, B[i], -w[i])


def wedge(a, x):
    z = {}
    for m, n in a.items():
        for i, b in enumerate(x):
            if b and not (m >> i & 1):
                k = m | (1 << i)
                z[k] = (z.get(k, 0) + n * b * (-1) ** bin(m >> i).count("1")) % prime
    return {i: c for i, c in z.items() if c}


# parameter coordinates b_1,...,b_{s-1}, height, each b_i in [0,height]
def test(d, s, p, branches):
    # Each spatial factor is either the tripod, or a line with two rays.
    dims = [2] * branches + [1] * (d - branches)
    opts = [[(1, 0), (0, 1), (-1, -1)] if r == 2 else [(1,), (-1,)] for r in dims]
    rank = sum(dims) + s
    a = p + s
    D = d + s
    C = [set() for _ in range(D + 1)]
    raysets = list(product(*opts))

    def vertex(t, ray):
        return (
            tuple(y * t[i] for i, e in enumerate(ray) for y in e) + tuple(t[d:]) + (1,)
        )

    def keep(U):
        return all(len({v[i] for v in U}) == 2 for i in range(rank - s, rank - 1))

    # The cone over each monotone path simplex is unimodular.
    for ray in raysets:
        for seq in permutations(range(D - 1)):
            w = [0] * (D - 1)
            P = [vertex(w, ray)]
            for i in seq:
                w[i] = 1
                P.append(vertex(w, ray))
            P = tuple(sorted(P))
            for j in range(s, D + 1):
                C[j].update(F for F in combinations(P, j) if keep(F))

    def incidence(F):
        # Rows in the tensor lattice modulo prime.
        B = {}
        t = {0: 1}
        for v in F:
            t = wedge(t, v)
        flags = [set(e) for e in opts]
        inds = 0
        for j, r in enumerate(dims):
            for v in F:
                piece = v[inds : inds + r]
                if any(piece):
                    flags[j] &= {piece}
            inds += r
        assert all(flags)
        for ray in product(*flags):
            ext = [
                vertex([int(j == i) for j in range(D - 1)], ray) for i in range(D - 1)
            ]
            ext.append(vertex([0] * (D - 1), ray))
            for W in combinations(ext, a - len(F)):
                z = t
                for v in W:
                    z = wedge(z, v)
                insert(B, z)
        return list(B.values())

    N = [0] * (a + 2)
    R = [0] * (a + 2)
    for j in range(s, a + 1):
        boundary = {}
        for F in sorted(C[j]):
            for beta in incidence(F):
                N[j] += 1
                row = {}
                if j == s:
                    # ordinary projection to base has absolute degree one or zero.
                    b = [v[-s:] for v in F]
                    f = {0: 1}
                    for v in b:
                        f = wedge(f, v)
                    addto(row, beta, f.get((1 << s) - 1, 0))
                else:
                    for i in range(j):
                        G = F[:i] + F[i + 1 :]
                        if G in C[j - 1]:
                            row.update(
                                {
                                    (G, k): ((-1) ** i * v) % prime
                                    for k, v in beta.items()
                                }
                            )
                insert(boundary, row)
        R[j] = len(boundary)
    H = [N[j] - R[j] - R[j + 1] for j in range(s, a)]
    return N[s : a + 1], R[s : a + 1], H


if __name__ == "__main__":
    for d, s, p, b in [
        (2, 2, 1, 2),
        (2, 2, 2, 2),
        (3, 1, 2, 2),
        (3, 2, 2, 0),
        (3, 2, 2, 1),
        (3, 2, 2, 3),
        (3, 2, 3, 1),
        (4, 1, 3, 1),
    ]:
        for prime in [2, 3, 5]:
            N, R, H = test(d, s, p, b)
            assert H == [0] * p, (N, R, H)
            print(
                "fan d,s,p,tripods",
                d,
                s,
                p,
                b,
                "mod",
                prime,
                "chains",
                N,
                "ranks incl. moment",
                R,
                "remaining",
                H,
            )
