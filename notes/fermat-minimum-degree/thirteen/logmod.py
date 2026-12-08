"""Direct log test at 2-adic cusps, independent of divisor arithmetic modulo 64."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import factorial, prod
from collections import Counter
from snyder_jets import forms

def asmod(x,mod):
    return x.numerator*pow(x.denominator,-1,mod)%mod

def polynomials(shapes):
    out=[]
    for coord,m in shapes:
        a,b,c=coord;sgn=(-1)**sum(i>j for s,i in enumerate(coord) for j in coord[s+1:])
        matrices=[]
        for i in range(1,9):
            for inds in combinations_with_replacement(range(m),i):
                k=sum(t+1 for t in inds)
                counts=Counter(inds); scale=Q((-2)**i*factorial(i-1),prod(factorial(v) for v in counts.values()))
                def val(v):
                    h,rem=divmod(k-v[a],13)
                    if h<0 or rem: return Q(0)
                    exponent=Q(v[b]-13,13)
                    coeff=prod((exponent-l)/(l+1) for l in range(h))
                    return sgn*(-1)**((13-v[b])%2)*scale*coeff
                coeff=[asmod(val(v)-val(w),64) for v,w in forms()]
                if any(coeff): matrices.append((inds,coeff))
        out.append(matrices)
    return out

def evalmod(co,shapes,polys,mod):
    vals=[0]*8;offs=0
    for (coord,m),mat in zip(shapes,polys):
        z=co[offs:offs+m];offs+=m
        for inds,col in mat:
            v=prod(z[i] for i in inds)%mod
            if v:
                for j,a in enumerate(col):vals[j]+=a*v
    return [q%mod for q in vals]

def check(shape):
    pol=polynomials(shape);d=sum(m for _,m in shape)
    points=[(0,)*d]
    for k in range(2,7):
        step=1<<(k-2); mod=2**k
        points=[tuple(x+step*v for x,v in zip(P,row)) for P in points for row in product(range(2),repeat=d)]
        points=[P for P in points if P[3]%2 and not any(evalmod(P,shape,pol,mod))]
        print(shape,mod,len(points),flush=True)
    assert not points
if __name__=='__main__':
    A=(0,1,2);B=(1,0,2)
    for shape in [[(A,4)],[(A,5)],[(A,4),(B,1)]]:check(shape)
