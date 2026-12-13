"""Independent exterior-algebra checks for an elliptic product.

On E^m with sum zero the last coordinate is minus the sum of the
first m-1. The restriction of the product polarization has matrix
I + 11^t. Integration against the exponential of this form factors
over the independent elliptic factors.
"""
from itertools import combinations, product
from functools import lru_cache
from math import comb


if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def det(a):
    """Fraction-free elimination, including the empty determinant."""
    a = [row[:] for row in a]
    if not a:
        return 1
    sign, last = 1, 1
    for i in range(len(a)-1):
        k = next((j for j in range(i, len(a)) if a[j][i]), None)
        if k is None:
            return 0
        if k != i:
            a[i], a[k] = a[k], a[i]
            sign *= -1
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                t = a[j][k]*a[i][i] - a[j][i]*a[i][k]
                assert t % last == 0
                a[j][k] = t // last
        last = a[i][i]
    return sign * a[-1][-1]


def wedge_sign(indices):
    return (-1)**sum(x > y for i, x in enumerate(indices) for y in indices[i+1:])


@lru_cache(None)
def local(m, u, v):
    # Bits 0 and 1 are the two generators on an elliptic factor.
    # The two inserted slots are distinct. Integrate the complement
    # by the corresponding minor in the restricted polarization.
    indices = [2*i+j for i,z in enumerate((u,v)) for j in range(2) if z >> j & 1]
    aa = [i for i in range(m-1) if 2*i not in indices]
    bb = [i for i in range(m-1) if 2*i+1 not in indices]
    if len(aa) != len(bb):
        return 0
    signs = wedge_sign(indices + [k for i,j in zip(aa,bb) for k in (2*i,2*j+1)])
    return signs * det([[1+int(i == j) for j in bb] for i in aa])


def matrix(n, q, m):
    rows = list(combinations(range(2*n), q))
    cols = [tuple(i for i in range(2*n) if i not in u) for u in rows]
    def slots(word):
        return tuple(2*int(2*i+1 in word) + int(2*i in word) for i in range(n))
    ss = list(map(slots, rows))
    tt = list(map(slots, cols))
    mat = []
    for i, u in enumerate(ss):
        row = []
        for j, v in enumerate(tt):
            z = m-1
            for x,y in zip(u,v):
                z *= local(m,x,y)
                if not z:
                    break
            if z:
                z *= (-1)**sum(int(u[a] in (1,2) and v[b] in (1,2))
                               for a in range(n) for b in range(a))
            # On coincident slots the rest contributes (m-1)^n.
            if i == j:
                z += wedge_sign(rows[i]+cols[j])*(m-1)**n
            row.append(z)
        mat.append(row)
    return mat


def rank_mod_p(mat, p=1000000007):
    a = [r[:] for r in mat]
    r = 0
    for k in range(len(a)):
        i = next((i for i in range(r,len(a)) if a[i][k] % p), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][k], -1, p)
        for j in range(r+1,len(a)):
            if a[j][k] % p:
                c = a[j][k]*inv % p
                for b in range(k,len(a)):
                    a[j][b] = (a[j][b] - c*a[r][b]) % p
        r += 1
    return r


def check():
    counts = dict(perfect=0, zero=0, leading=0)
    for n in range(2, 6):
        for q in range(2*n+1):
            for m in range(2*n+5, 2*n+9):
                a = matrix(n, q, m)
                if q in (1,2*n-1):
                    assert all(y == 0 for row in a for y in row)
                    counts['zero'] += 1
                else:
                    assert rank_mod_p(a) == comb(2*n,q), (n,q,m)
                    counts['perfect'] += 1
        # Independent leading-coefficient check on h^a alpha, h^(n-a-1) beta.
        # Choose alpha, beta on the first curve, then sum over distinct
        # subsets in the other factors. Cancel factorials on both sides.
        for a in range(n):
            values = []
            for m in range(3,n+4):
                slots = list(range(n-1))
                off = 0
                for u,v in product(combinations(slots,a), combinations(slots,n-a-1)):
                    w = local(m,1,2)
                    for j in slots:
                        w *= local(m,3*int(j in u),3*int(j in v))
                    off += w
                values.append(comb(n-1,a)*(m-1)**n + (m-1)*off)
            for _ in range(n):
                values = [y-x for x,y in zip(values,values[1:])]
            from math import factorial
            c = comb(n-1,a)
            assert values == [factorial(n)*c*(1-c)]
            counts['leading'] += 1
    print("Elliptic products E^n, n = 2 through 5, all cohomology degrees.")
    print("Perfect pairing matrices, certified by full rank modulo 1000000007:",counts['perfect'])
    print("Zero matrices in the two excluded degrees, exact:",counts['zero'])
    print("Odd leading-coefficient identities by finite differences, exact:", counts['leading'])


if __name__ == "__main__":
    check()
