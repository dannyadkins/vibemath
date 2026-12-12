"""Checks for the rank test, field of constants, and split parameter algebra."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod


def rows_on_conic(t, h):
    # Coordinates (1,t,t²). Sort all ternary monomials by their exponents.
    return [F(t)**(j + 2*k) for j in range(h+1) for k in range(h+1-j)]


def rank(rows):
    basis = {}
    for row in rows:
        v = row[:]
        for j, u in basis.items():
            v = [x-v[j]*y for x,y in zip(v,u)]
        j = next((i for i,x in enumerate(v) if x), None)
        if j is not None:
            basis[j] = [x/v[j] for x in v]
    return len(basis)


def ranks():
    # Compare with the Hilbert function of a conic. Counting columns instead
    # would detect the equation of the conic itself as a separating form.
    count = 0
    for h in range(1,6):
        pool = [rows_on_conic(t,h) for t in range(-6,7)]
        m = comb(h+2,2)
        assert len(pool[0]) == m
        full = rank(pool)
        assert full == 2*h+1
        if h > 1:
            assert full < m
        for size in range(1,9):
            for subset in combinations(pool[:8], size):
                r = rank(subset)
                assert r == min(size, full)
                padded = list(subset) + [subset[0]]*max(0,m-size)
                assert rank(padded) == r
                count += 1
    print(f"Checked {count} evaluation ranks on the conic, including repeated rows.")


def separations():
    # In Q(sqrt(2)) a single separating equation has coefficients a_i+b_i sqrt(2).
    # The two coordinates of its value on an extension point may both be nonzero.
    def times(x,y):
        return x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]

    def dot(x,y):
        return tuple(map(sum,zip(*(times(u,v) for u,v in zip(x,y)))))

    row = [(1,0), (1,0), (1,0)]
    pt = [(1,0), (0,1), (2,0)]
    count = 0
    for a in range(-3,4):
        for b in range(-3,4):
            for c in range(-3,4):
                for d in range(-3,4):
                    co = [(a,b), (c,d), (-a-c,-b-d)]
                    assert dot(co, row) == (0,0)
                    if dot(co,pt) == (0,0):
                        continue
                    parts = [[(v[i],0) for v in co] for i in (0,1)]
                    assert all(dot(u,row) == (0,0) for u in parts)
                    assert any(dot(u,pt) != (0,0) for u in parts)
                    count += 1
    print(f"Descended {count} separating equations from Q(sqrt(2)).")


def controls():
    # P=t(t-1) allows two tuples to agree at one root and differ at the other.
    assert (0,0) != (0,1)
    assert [0 != t for t in (0,1)] == [False,True]
    # A private witness for z²=2 exists over an algebraic closure.
    # The constant-field test on z would exclude a valid primary assignment.
    # For a primary x, however, x²=2 and u(x²-2)=1 give the unit ideal:
    # the first equation times u minus the second equation is 1.
    q = {(2,0):1, (0,0):-2}
    uq = {(i,j+1):v for (i,j),v in q.items()}
    inv = {**uq,(0,0):-1}
    cert = {ij:uq.get(ij,0)-inv[ij] for ij in inv if uq.get(ij,0)!=inv[ij]}
    assert cert == {(0,0):1}
    # For monic P with distinct roots evaluation in a power basis is injective.
    for e in range(1,9):
        roots = range(-3,e-3)
        assert rank([[F(x)**i for i in range(e)] for x in roots]) == e
        assert prod(y-x for x,y in combinations(roots,2))
    print("Split-root and algebraic-constant controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ranks()
    separations()
    controls()
