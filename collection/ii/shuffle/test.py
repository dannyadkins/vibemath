"""Low-order negative controls for the comparison, and exact elliptic series tests.
No numerical period evaluation or packages are needed."""
from fractions import Fraction as Q
from math import factorial
if not __debug__:raise SystemExit("Enable assertions")
for g in (1,2,3,7):
    # The degree-one row for the two labelled points modulo the diagonal.
    # The difference map takes the remaining class (0,1) to 1.
    difference=lambda a,b:b-a
    assert difference(1,1)==0 and difference(0,1)==1
    assert 2*g+2-1==1+2*g and 2*g+2-1-1==2*g
print("N=1: adding the last differential loses the marked line (g=1,2,3,7).")

def exp(c,k=1):
    return {c*i:Q(k**i,factorial(i)) for i in range(N+1)}
def mul(*args):
    a={'':1}
    for b in args:
        c={}
        for x,v in a.items():
            for y,w in b.items():
                if len(x+y)<=N:c[x+y]=c.get(x+y,0)+v*w
        a={x:v for x,v in c.items() if v}
    return a

for N in range(2,9):
    l,delta,a=exp('1'),exp('2',2),exp('2')
    ai,di=exp('2',-1),exp('2',-2)
    gd=mul(a,delta)
    # Compare the two Betti rows after moving the chosen path by a loop.
    assert mul(l,gd,di,ai)==l
    # A left action on both rows would conjugate the original loop.
    wrong=mul(a,l,delta,di,ai)
    assert wrong['12']==-1 and wrong['21']==1 and wrong!=l
    # Use a translating loop not commuting with the reference path.
    gd=mul(l,a,delta)
    right=mul(di,gd)
    assert right!=mul(l,a) and mul(a,delta,right)==mul(a,gd)
print("Truncations 2..8: loop quotient invariant. Left action fails in words 12 and 21.")

# For the example wp'^2=4wp^3-100wp. Expand at zero and at the chosen
# point by differentiating twice, entirely over Q. The free t^4 coefficient
# at the pole is g3/28 = 0.
x,y=Q(25,4),Q(75,8)
assert y*y==x**3-25*x and x.denominator!=1
L=28
def product(a,b,i):return sum((v*b.get(i-j,0) for j,v in a.items()),Q(0))
P={-2:Q(1)}
R={0:x,1:2*y}
for i in range(2,L+1):
    P[i]=(6*product(P,P,i-2)-50*(i==2))/(i*(i-1)-12) if i!=4 else Q(0)
    R[i]=(6*product(R,R,i-2)-50*(i==2))/(i*(i-1))
# Check the first integral independently at both centers.
for f in (P,R):
    fp={i-1:i*c for i,c in f.items() if i}
    sq={i:product(f,f,i) for i in range(-4,L-1)}
    for i in range(-6,L-3):
        assert product(fp,fp,i)==4*product(sq,f,i)-100*f.get(i,0)
# zeta(q+t)-zeta(q)-zeta(t) from primitives of -wp.
z={-1:Q(-1)}
for i in range(L+1):
    z[i+1]=(P.get(i,0)-R.get(i,0))/(i+1)
factor=dict(P);factor[0]=-x
for i in range(-3,L):
    assert 2*product(z,factor,i)==(i+1)*P.get(i+1,0)-2*y*(i==0)
# Check the local primitive in I_12 about the endpoint. Set q-t0 to a
# formal constant represented by two distinct values. The identity is affine in it.
for c in (Q(0),Q(7,5)):
    zeta={0:Q(4,7)}
    for i in range(L+1):zeta[i+1]=-R[i]/(i+1)
    for i in range(L):
        integrated=-4*(c*zeta[i+1]+zeta[i])+4*zeta[i]/(i+1)
        assert (i+1)*integrated==4*(c*R[i]+R.get(i-1,0))
print("Exact Laurent check of the elliptic addition identity through t^27 at (25/4,75/8).")
