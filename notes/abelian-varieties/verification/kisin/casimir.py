"""Independent exact checks for the four-dimensional projection.
Python 3, standard library only. Vectors are row-major 4 x 4 matrices.
"""
from fractions import Fraction as F
from itertools import product
from math import prod

pairs = list(product(range(4), repeat=2))
def matrix(fn): return tuple(F(fn(i,j)) for i,j in pairs)
def unit(i,j): return matrix(lambda r,c:int((r,c)==(i,j)))
def scale(c,A): return tuple(c*a for a in A)
def add(*args): return tuple(map(sum,zip(*args)))
def mul(A,B):
    return matrix(lambda i,j:sum(A[4*i+k]*B[4*k+j] for k in range(4)))
def tr(A): return sum(A[::5])
def tracepair(A,B): return sum(A[4*i+j]*B[4*j+i] for i,j in pairs)
def bracket(A,B): return add(mul(A,B),scale(-1,mul(B,A)))
def det(cols):
    a = list(map(list,zip(*cols)))
    n = len(a)
    d = F(1)
    for c in range(n):
        r = next(i for i in range(c,n) if a[i][c])
        if c != r:
            a[c],a[r] = a[r],a[c]
            d *= -1
        d *= a[c][c]
        for i in range(c+1,n):
            t = a[i][c]/a[c][c]
            a[i] = list(add(a[i],scale(-t,a[c])))
    return d
I = matrix(lambda i,j:int(i==j))
H = matrix(lambda i,j:(3-2*i) if i==j else 0)
X = matrix(lambda i,j:j if j==i+1 else 0)
Y = matrix(lambda i,j:(4-i) if i==j+1 else 0)
assert bracket(X,Y)==H and bracket(H,X)==scale(2,X) and bracket(H,Y)==scale(-2,Y)
def P(A):
    return add(scale(tracepair(A,H)/20,H),scale(tracepair(A,Y)/10,X),
               scale(tracepair(A,X)/10,Y))
basis = [unit(i,j) for i,j in pairs]
dual = [(P(unit(i,j)),P(unit(j,i))) for i,j in pairs]
def L(A):
    return add(scale(tr(A),I),*(bracket(x,bracket(y,A)) for x,y in dual))
for A in basis:
    assert P(P(A))==P(A) and tr(P(A))==0
    for B in basis:
        assert P(bracket(P(A),B))==bracket(P(A),P(B))
print('Idempotence, zero trace and bracket identities passed on all basis inputs.')
d = det([L(A) for A in basis])
assert d == 4*prod(F(j*(j+2),20)**(j+1) for j in (2,4,6))
print('det L =',d)
# The trace identity is a polynomial of degree <= 4 in each variable.
# The grid {0,...,4} cubed certifies the polynomial over Q by interpolation.
def defect(A):
    B=mul(A,A)
    return 100*tracepair(B,B)-41*tr(B)**2
for a,b,c in product(range(5),repeat=3):
    assert defect(add(scale(a,H),scale(b,X),scale(c,Y)))==0
J = matrix(lambda i,j: (1 if i>=2 else -1) if i==j else 0)
assert mul(J,J)==I and defect(J)==-256
print('Quartic on Lie algebra verified by exact interpolation. Involution defect =',defect(J))

# Independent check that the polynomial-identity blocks used by Lean
# are precisely the restrictions of the double commutator.
blocks = {
    0: [[3,-3,0,0],[-3,7,-4,0],[0,-4,7,-3],[0,0,-3,3]],
    1: [[6,-2,0],[-6,8,-2],[0,-6,6]],
   -1: [[6,-6,0],[-2,8,-6],[0,-2,6]],
    2: [[9,-1],[-9,9]],
   -2: [[9,-9],[-1,9]],
    3: [[12]], -3: [[12]]
}
def T(A): return scale(5,add(L(A),scale(-tr(A),I)))
for d,mat in blocks.items():
    inds=[4*i+j for (i,j) in pairs if j-i==d]
    for j,ind in enumerate(inds):
        A=basis[ind]
        B=T(A)
        expected = add(*(scale(row[j],basis[i]) for i,row in zip(inds,mat)))
        assert B == expected
        B2 = T(B)
        assert add(T(B2),scale(-20,B2),scale(108,B),scale(-144,A))==scale(-36*tr(A),I)
print('All seven coordinate blocks and the cubic contraction certificate passed.')
