"""Regularity, orbit sizes and the simultaneous logarithm test at the exponent prime.

Run with python-flint. No integer factorization, height bound, or class-group
database is used. For 29 see independent29.py for a second construction.
"""
from fourth import constraints
from math import comb, isqrt
from flint import nmod_mat, nmod_poly

EXAMPLES = (11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 53, 61, 71, 73, 89, 97, 107, 109, 113, 127, 139, 181)


def regular(p):
    assert p >= 11 and all(p % d for d in range(2, isqrt(p) + 1))
    bernoulli = [1]
    for k in range(1, p - 2):
        v = -sum(comb(k + 1, j) * u for j, u in enumerate(bernoulli))
        bernoulli.append(v * pow(k + 1, -1, p) % p)
    return all(bernoulli[2::2])


def orbit_blocks(p):
    t = nmod_poly([0, 1], p)
    section = nmod_poly([0] + [(-1)**j * (comb(p, j) // p) for j in range(1, p)], p)
    standard = t * (t - 1) * (t*t - t + 1)**(1 if p % 6 == 5 else 2)
    residual, rem = divmod(section, standard)
    assert not rem and residual.gcd(standard).degree() == 0
    mult = {tuple(map(int, f.coeffs())): m for f, m in residual.factor()[1]}
    factors = set(mult)
    result = []
    while factors:
        key = next(iter(factors))
        orbit = {key}
        pending = [key]
        while pending:
            co = pending.pop()
            f = nmod_poly(list(co), p)
            for h in (f(1 - t), nmod_poly(list(reversed(co)), p)):
                monic = h * pow(int(h.leading_coefficient()), -1, p)
                other = tuple(map(int, monic.coeffs()))
                if other not in orbit:
                    orbit.add(other)
                    pending.append(other)
        assert orbit <= factors
        factors -= orbit
        h = nmod_poly([1], p)
        for k in orbit:
            h *= nmod_poly(list(k), p)
        assert all(mult[x] == mult[key] for x in orbit)
        result.append((h, mult[key]))
    assert sum(h.degree()*m for h,m in result) == residual.degree()
    return sorted(result, key=lambda t: (t[0].degree(), tuple(map(int, t[0].coeffs()))))


def orbit_polynomials(p):
    result = orbit_blocks(p)
    assert all(m == 1 for h,m in result)
    return [h for h,m in result]


def orbits(p):
    return [h.degree() for h in orbit_polynomials(p)]


def wild(p, r):
    u = pow(r, r, p*p) * pow(r + 1, -r - 1, p*p) % (p*p)
    return pow(u, p - 1, p*p) != 1


def block(p, r, caps, h, width=3):
    # Residue algebra F_p[w]/(w^2-w+1) in the basis 1,w, including the split case.
    sixth = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    g = (p - 1)//2
    indices = [i for i in range(1, p) if i + r*i % p < p]
    assert len(indices) == g
    vand = nmod_mat([[pow(i, k, p) for k in range(-1, g-1)] for i in indices], p)
    rows = []
    for i in indices:
        b = r*i % p
        c = p - i - b
        scale = pow(1+r, -i-b, p)*pow(r, b, p) % p
        # Cyclically relabel (X,Y,Z). The signs use the chart Z=-1.
        row = []
        for (a1, c1), cap in zip(((i, c), (b, i), (c, b)), caps):
            row.extend((-1)**(c+c1) * (m == a1) for m in range(1, cap+1))
        # w^i (1-w)^(b-p) times binomial(i-1+b*alpha, m-1).
        x, y = sixth[(i-b+p) % 6]
        e, f = (i-1, b) if p % 6 == 5 else (i-1+b, -b)
        for k in range(h):
            row.extend((x, y))
            inv = pow(k+1, -1, p)
            u, v = (e-k)*inv, f*inv
            x, y = (x*u-y*v) % p, (x*v+y*u+y*v) % p
        rows.append([j*pow(scale, -1, p) % p for j in row])
    # Columns of W are the two conjugate power sums after an invertible
    # change of basis, equivalently traces against 1 and w.
    return constraints(p, r, (vand.inv()*nmod_mat(rows, p)).tolist(), width)


def matrix(p, d):
    caps = [d, d//2, d//3]
    return [row for r in range(1, p-1) if wild(p, r)
            for row in block(p, r, caps, d//2)]


def high_cusp(p, d, rows, lo, hi, rlist=None):
    """Separate all first-cusp indices in [lo, hi] from the other columns.

    m is the largest index attaining the minimum coefficient valuation in
    the first cusp polynomial. Extra columns permit all correction terms,
    even mutually incompatible ones. A failed interval can be subdivided.
    """
    if lo > hi:
        return []
    if rlist is None:
        rlist = [r for r in range(1, p-1) if wild(p, r)]
    assert len(rows) == 3*len(rlist)
    start_z = d + d//2
    start_w = start_z + d//3
    remaining = d-lo
    others = (list(range(d, d+remaining))
              + list(range(start_z, start_z+remaining//2))
              + list(range(start_w, start_w+2*(remaining//2))))
    extra = [(i, j) for j in range(1, hi//(p-hi)+1)
             for i in range(1, hi-j*(p-hi)+1)]
    full = []
    for k, row in enumerate(rows):
        r = rlist[k//3]
        full.append(row[:hi] + [row[i] for i in others]
                    + [row[i-1]*pow(i*r, j, p) % p for i, j in extra])
    mat = nmod_mat(full, p)
    rank = mat.rank()
    reduced = nmod_mat([row[:lo-1]+row[hi:] for row in full], p)
    rank_without = reduced.rank()
    if rank == rank_without + (hi-lo+1):
        return [(lo, hi, mat.ncols(), rank, rank_without)]
    assert lo < hi, (p, lo, hi, mat.ncols(), rank, rank_without)
    mid = (lo+hi)//2
    return high_cusp(p, d, rows, lo, mid, rlist) + high_cusp(p, d, rows, mid+1, hi, rlist)


def check(p):
    assert regular(p)
    sizes = orbits(p)
    d = sum(sizes) - 1
    rows = [list(map(int, row)) for row in matrix(p, d)]
    mat = nmod_mat(rows, p)
    rank = mat.rank()
    assert rank == mat.ncols() == d + 3*(d//2) + d//3
    # Recheck by reducing the transposed matrix.
    _, n = mat.transpose().rref()
    assert n == rank
    intervals = high_cusp(p, d, rows, (p+1)//2, d)
    assert [i for l, h, *_ in intervals for i in range(l, h+1)] == list(range((p+1)//2, d+1))
    print(p, sizes, mat.nrows(), mat.ncols(), rank, intervals, flush=True)
    return sizes


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("p, nonstandard orbits, rows, columns, rank, high cusp (lo, hi, columns, rank, rank after deletion)")
    exact = {}
    for p in EXAMPLES:
        sizes = check(p)
        if len(sizes) == 1:
            exact[p] = sizes[0]
    assert exact == {11: 6, 13: 6, 19: 12, 23: 18, 29: 24, 139: 132, 181: 174}
    print("Single-orbit cases:", exact)
