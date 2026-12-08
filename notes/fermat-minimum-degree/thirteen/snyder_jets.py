"""Cotangent ranks of the two Snyder Prym maps in characteristic two."""
from collections import Counter
from functools import cache
from snyder_sieve import inventory, mul, power, bits, pivots

def multiply(n,x,y):
    z=[0]*len(x)
    for i,a in enumerate(x):
        for j,b in enumerate(y[:len(x)-i]):
            z[i+j]^=mul(n,a,b)
    return z

def exp(n,x,k):
    unitorder=((1<<n)-1)*(1<<(len(x)-1).bit_length())
    if k<0:
        assert x[0];k%=unitorder
    z=[1]+[0]*(len(x)-1)
    while k:
        if k&1: z=multiply(n,z,x)
        x=multiply(n,x,x);k>>=1
    return z

def forms():
    triples={(i,j,13-i-j) for i in range(1,12) for j in range(1,13-i)
             if (j-3*i)%13==0 or (i-3*j)%13==0}
    diffs=[]
    while triples:
        v=min(triples); a,b,c=v
        u=(c,a,b);w=(b,c,a)
        triples-=set([v,u,w]);diffs.extend([(v,u),(v,w)])
    return diffs

@cache
def jets(n, xyz, m, v):
    c=next(i for i in range(3) if xyz[i]); b=next(i for i in range(3) if i!=c and xyz[i])
    a=3-b-c
    u=mul(n,xyz[a],power(n,xyz[c],-1))
    x=[u]+([1]+[0]*(m-2) if m>=2 else [])
    yp=exp(n,x,13);yp[0]^=1
    order=((1<<n)-1)*(1<<(m-1).bit_length())
    y=exp(n,yp,pow(13,-1,order) or 1)
    assert y[0]==mul(n,xyz[b],power(n,xyz[c],-1))
    co=multiply(n,exp(n,x,v[a]-1),exp(n,y,v[b]-13))
    return sum(q<<(n*i) for i,q in enumerate(co))

def rank(D):
    rows=[]
    for v,w in forms():
        row=0
        for (n,xyz),m in Counter(D).items():
            row=(row<<(n*m)) | (jets(n,xyz,m,v)^jets(n,xyz,m,w))
        rows.append(row)
    return len(pivots(rows))

def divisors(d):
    pts=sum((inventory(n) for n in range(1,d+1)),[])
    def rec(rem,i):
        if not rem: yield ()
        for j in range(i,len(pts)):
            n,pt=pts[j]
            if n>rem:break
            for tail in rec(rem-n,j):yield (pts[j],)+tail
    return rec(d,0)

if __name__=='__main__':
    for d in (3,4,5):
        a=Counter()
        for D in divisors(d):
            known=all(n<=2 for n,pt in D)
            a[(known,rank(D))]+=1
        print(d,sorted(a.items()))
