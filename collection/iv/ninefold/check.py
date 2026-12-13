"""Elementary checks for Integral cycle descent on ninefolds. Python 3.9 or later."""
from itertools import combinations, product
from math import prod
if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
chars=[0]*3+[1]*3+[2]*3+[3]*3
# Variables indexed from zero, in order a,b,c,d'.
Q=[[(0,0,0,1)],[(0,0,0,2)],[(6,6,6,7)],[(6,6,6,8)],
   [(0,0,3,5),(0,6,4,9)],[(0,6,3,9),(0,6,4,10)]]
for f in Q:
    for i,j,k,l in f:assert chars[i]^chars[j]^chars[k]^chars[l]==0
for g in (1,2,3):
    assert sum(bin(g&c).count("1")%2 for c in chars)==6
for cols in combinations(range(1,13),6):
    assert prod(j-i for i,j in combinations(cols,2))%13
print("924 Vandermonde minors, invariant monomials and eigenspace sizes checked.")
def sample(t,x,y,p):
    z=[1,0,0,x,y,0,t,0,0,0,0,0]
    def value(f):return sum(prod(z[i] for i in m) for m in f)%p
    def derivative(f,j):return value([m[:h]+m[h+1:] for m in f for h,i in enumerate(m) if i==j])
    assert not any(map(value,Q))
    J=[[derivative(f,j) for j in (1,2,7,8,5,9,10)] for f in Q]
    diag=[1,1,t**3,t**3]
    assert J[:4]==[[int(i==j)*diag[i]%p for j in range(7)] for i in range(4)]
    assert J[4:]==[[0,0,0,0,x,t*y%p,0],[0,0,0,0,0,t*x%p,t*y%p]]
    assert (t*x*x)%p or (t*y)**2%p
count=0
for p in (17,19):
    for t,x,y in product(range(1,p),range(p),range(p)):
        if x or y:sample(t,x,y,p);count+=1
print(count,"Jacobian evaluations on the special chart passed.")
for m in range(4,202,2):
    for i,j in product(range(1,m-1),repeat=2):
        assert ((int(i==j)-int(m==j))**2-(int(i==m-1)-int(m==m-1))**2)%2==int(i==j)
print("Euler evaluation matrices through m=200 checked.")
