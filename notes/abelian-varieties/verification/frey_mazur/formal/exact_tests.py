"""Exact small examples for orders, trace denominators and isogenies. Pure Python 3."""
from itertools import product
from math import gcd, prod


def orders():
    """O_m in Z x Z shares the short rational basis (1,1), (d,0) whenever m|d."""
    total = pairs = 0
    for d in range(1, 13):
        D = d*d
        frame = ((1, 1), (d, 0))
        def trace(*args):
            return sum(map(prod, zip(*args)))
        tables = tuple(trace(*xs) for n in [2, 3] for xs in product(frame, repeat=n))
        assert tables[:4] == (2, d, d, D)
        assert tables[0]*tables[3] - tables[1]*tables[2] == D
        seen = set()
        for m in range(1, d+1):
            if d % m:
                continue
            total += 1
            # The integral basis of O_m instead has determinant m^2.
            assert trace((m, 0), (m, 0))*2 - trace((m, 0))**2 == m*m
            def member(x, y):
                return (x-y) % m == 0
            def c(x, y):
                return ((x+y) % D, d*x % D)
            residue = frozenset(c(x, y) for x in range(D) for y in range(D) if member(x, y))
            assert residue not in seen
            pairs += len(seen)
            seen.add(residue)
            # Membership in the recovered lattice, also outside the fundamental box.
            for x, y in product(range(-2*d, 2*d+1), repeat=2):
                assert member(x, y) == (c(x, y) in residue)
            # Lift the standard coordinate directions after multiplying by D.
            for a, b in [(0, D), (D, 0)]:
                x = b // d
                y = a - x
                assert member(x, y) and (x+y, d*x) == (a, b)
    print(f"{total} integral orders checked across 12 frames. Residues separate all {pairs} pairs with identical tables.")


def mm(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row, col)) for col in zip(*b)) for row in a)


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def mat(m, n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(m))


def scalar(c, a):
    return tuple(tuple(c*x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))


def lift():
    """End(E^3)=M_3(Z[i]) in rank-six integral homology, with End(E)=Z[i]."""
    eye = ((1, 0), (0, 1))
    ii = ((0, -1), (1, 0))
    real = ((1, 0), (0, 0))
    zero = scalar(0, eye)
    def col(*blocks):
        return tuple(row for block in blocks for row in block)
    def row(*blocks):
        return tuple(tuple(x for block in blocks for x in block[j]) for j in range(2))
    j = col(zero, zero, eye)
    l = row(zero, zero, eye)
    basis = [mat(6, 6, lambda i,j: z[i%2][j%2] if (i//2,j//2)==(a,b) else 0)
             for a,b,z in product(range(3), range(3), [eye, ii])]
    cm = mat(6, 6, lambda i,j: ii[i%2][j%2] if i//2 == j//2 else 0)
    assert mm(l,j) == eye
    equations = cases = points = 0
    for t in range(-4, 5):
        # k(x)=(x,t*x,0), s(x,y,z)=x+Re(y-t*x).
        k = col(eye, scalar(t, eye), zero)
        s = row(add(eye,scalar(-t,real)),real,zero)
        assert mm(s,k) == eye and mm(s,cm) != mm(ii,s)
        # w represents 2 times L(v)=Tr(j s v) and commutes with the complex structure.
        w = mm(j, row(scalar(2-t,eye), eye, zero))
        assert mm(cm,w) == mm(w,cm)
        assert mm(w,k) == scalar(2,j)
        assert mm(w,mm(k,l)) == scalar(2,mm(j,l))
        for v in basis:
            assert tr(mm(w,v)) == 2*tr(mm(mm(j,s),v))
            equations += 1
        # At least one L(v) is odd, while the trace of a Gaussian matrix is even.
        assert any(tr(mm(mm(j,s),v)) % 2 for v in basis)
        for n in range(1, 25):
            for m in range(n):
                # In the first two axes det[a k] = -n, so the kernel of this
                # isogeny on E^2 has order n^2. It contains graph([m] on E[n]).
                a = col(scalar(-m,eye), scalar(n-t*m,eye), zero)
                u = scalar(-1,mm(l,mm(w,a)))
                assert u == scalar(2*m-n,eye)
                cases += 1
                for x,y in product(range(n),repeat=2):
                    p = ((x,), (y,))
                    fp = scalar(m,p)
                    assert all(z[0] % n == 0 for z in add(mm(a,p),mm(k,fp)))
                    assert all(z[0] % n == 0 for z in add(mm(u,p),scalar(-2,fp)))
                    points += 1
    print(f"{equations} basis trace identities and {cases} graph maps checked. All {points} torsion point evaluations passed.")
    print("Each lattice splitting failed complex linearity. Each functional required the factor 2.")


def exchange():
    """Composite levels where the scalar test on the two composites is silent."""
    count = lifts = 0
    for n, d in [(4, 2), (8, 4), (9, 3), (12, 6)]:
        assert d % n and d*d % n == 0 and gcd(n,d) > 1
        for a,b,c,e in product(range(n), repeat=4):
            det = a*e-b*c
            if gcd(det,n) != 1:
                continue
            count += 1
            inv = pow(det,-1,n)
            f = ((a,b),(c,e))
            g = ((e*inv,-b*inv),(-c*inv,a*inv))
            for left,right in [(f,g),(g,f)]:
                composite = mm(scalar(d,left),scalar(d,right))
                assert all(x % n == 0 for row in composite for x in row)
            # All 16 adjacent choices of representatives for the four entries.
            for i,j,k,l in product([0,1],repeat=4):
                x,y,z,w = (d*a%n-n*i, d*b%n-n*j, d*c%n-n*k, d*e%n-n*l)
                assert x*w-y*z != 0
                lifts += 1
        # At the excluded boundary the zero morphism lifts n times every map.
        assert all((n*x) % n == 0 for x in range(n))
    print(f"Checked {lifts} integral lifts of {count} bijections at levels 4, 8, 9 and 12. Both composites vanished modulo the level.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    orders()
    lift()
    exchange()
