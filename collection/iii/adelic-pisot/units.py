"""Pisot units for adelic specialization. Python 3.9+, standard library.
Coefficient lists are in order of increasing exponent. Select the largest
real root. The dyadic prime search follows the December companion program.
"""
from math import isqrt, prod
from functools import lru_cache
from itertools import islice
import sys,json


def prime(n):
    return n >= 2 and all(n % j for j in range(2,isqrt(n)+1))


@lru_cache(None)
def dyadic(e):
    m = e//2+1
    lo = (1 << e) >> m
    for h in islice(range(lo+1,2*lo,2), 10000):
        n = 1+(h << m)
        for w in range(2,32):
            if pow(w,(n-1)//2,n)==n-1:
                return n,w
    return next(n for n in range((1 << e)+1,2 << e,2) if prime(n)),0


def strip(v):
    while v and v[-1]==0:
        v.pop()
    return v


def rest(f,g,p):
    x=strip([a%p for a in f])
    iv=pow(g[-1],-1,p)
    while len(x)>=len(g):
        c=x[-1]*iv%p
        k=len(x)-len(g)
        for i,t in enumerate(g):
            x[i+k]=(x[i+k]-c*t)%p
        strip(x)
    return x


def coprime(f,g,p):
    f=strip([a%p for a in f])
    g=strip([a%p for a in g])
    while g:
        f,g=g,rest(f,g,p)
    return len(f)==1


def irreducible(f,p):
    # Every reducible polynomial of degree n has an irreducible factor
    # of degree at most floor(n/2). Degree i factors divide X^(p^i)-X.
    x=[0,1]
    for _ in range((len(f)-1)//2):
        y=[0]*(p*len(x))
        y[::p]=x
        x=rest(y,f,p)
        z=x+[0,0]
        z[1]-=1
        if not coprime(z,f,p):
            return False
    return True


@lru_cache(None)
def first(n,p):
    for k in range(1,p**n):
        if k%p==0:
            continue
        v=[]
        for _ in range(n):
            k,a=divmod(k,p)
            v.append(a)
        v.append(1)
        if irreducible(v,p):
            return v
    raise ArithmeticError('No irreducible found')


def shape(d):
    m=d//2
    v=[0]*(2*m+1)
    v[0],v[m],v[2*m]=1,-2,1
    if d%2:
        v=[a-b for a,b in zip([0]+v,v+[0])]
    return v


def schedule(d,a=None):
    e=(d-1).bit_length()
    if a is None:
        a=e.bit_length()
    if not isinstance(a,int) or not 2<=a<=e:
        raise ValueError('Require an integer a with 2 <= a <= ceil(log2(d))')
    return e,e*a


def targets(d):
    l,_=schedule(d)
    s=(-1)**d
    yield 2,first(d,2)
    f=first(d-1,3)
    u=(s*pow(f[0],-1,3))%3
    yield 3,[(a+u*b)%3 for a,b in zip([0]+f,f+[0])]
    for t in range(5,l+1):
        if not prime(t):
            continue
        k=t-1
        v=[0]*(d+1)
        v[0]-=1
        v[k]+=1
        for shift,c in ((0,s+1),(d-2*k,1)):
            v[shift]+=c
            v[shift+k]-=2*c
            v[shift+2*k]+=c
        yield t,[a%t for a in v]


def adjust(d,q,M,initial):
    c=initial.copy()
    roots=[-1]+[0]*(d//2-1)+[1]
    for j in range(d//2+1):
        if coprime(roots,c,q):
            return j,c
        c[1]-=M
    raise ArithmeticError('No coprime perturbation')


def unit(d,a=None):
    if d<2:
        raise ValueError('Degree must be at least two')
    if d==2:
        return dict(d=2,coefficients=[1,-3,1])
    l,e=schedule(d,a)
    q,w=dyadic(e)
    choices=list(targets(d))
    M=prod(p for p,_ in choices)
    G=shape(d)
    weights=[(M//p)*pow(q*(M//p),-1,p) for p,_ in choices]
    coeff=[0]*(d+1)
    for i in range(1,d):
        coeff[i]=sum((v[i]-G[i])*u for (_,v),u in zip(choices,weights))%M-M
    coeff[d-1]-=3*d*M
    j,coeff=adjust(d,q,M,coeff)
    return dict(d=d,q=q,witness=w,M=M,j=j,
                coefficients=[a+q*b for a,b in zip(G,coeff)])


if __name__=='__main__':
    for x in sys.argv[1:]:
        print(json.dumps(unit(int(x)),sort_keys=True))
