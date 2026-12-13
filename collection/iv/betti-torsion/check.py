"""Check the floor conventions in the exact-order count and the products in CH((P^1)^d)."""
from math import gcd
from fractions import Fraction as Q
if not __debug__:raise SystemExit('Enable assertions')
# Identity after clearing denominators in the rational family.
# Use ascending coefficients in the variable s=t^2. Check
# (2x)(2x-2)((2-s)(x-lambda))=4s(2-s) and lambda(0)=2.
def convolution(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return out
assert convolution(convolution([0, 1], [-2, 1]), [-4]) == convolution([0, 4], [2, -1])
assert Q(4, 2) == 2
print("Section identity after clearing denominators passed.")

def mu(n):
    s=1
    i=2
    while i*i<=n:
        if n%i==0:
            n//=i
            s=-s
            if n%i==0:return 0
        i+=1
    return -s if n>1 else s
def interval(lo,hi,n):
    return range(int(lo*n)+1,-int(-(hi*n)//1))
for I,J in [((Q(1,7),Q(4,7)),(Q(2,5),Q(7,8))),((Q(0),Q(1,4)),(Q(0),Q(1,5)))]:
    area=(I[1]-I[0])*(J[1]-J[0])
    for n in range(1,155):
        d=[r for r in range(1,n+1) if n%r==0]
        total=sum(mu(r)*len(interval(*I,n//r))*len(interval(*J,n//r)) for r in d)
        brute=sum(gcd(i,j,n)==1 for i in interval(*I,n) for j in interval(*J,n))
        density=sum(Q(mu(r),r*r) for r in d)
        assert total==brute and density>=Q(1,2)
        assert abs(total-area*n*n*density)<=sum(2*n//r+1 for r in d)
    print('Open rectangle of area',area,'passed direct counts for orders 1 through 154')
def mul(A,B):
    C={}
    for i,s in A.items():
        for j,t in B.items():
            if i&j:continue
            C[i|j]=C.get(i|j,0)+s*t
    return {i:s for i,s in C.items() if s}
R={0:1}
evens=0
for m in range(11):
    assert mul(R,{1<<j:1 for j in range(2*m)})=={}
    assert mul(R,{evens:1})=={(1<<(2*m))-1:1}
    R=mul(R,{1<<(2*m):1,1<<(2*m+1):-1})
    evens|=1<<(2*m+1)
print('Primitive product and left inverse passed in codimensions 1 through 11')
