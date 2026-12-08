"""Riemann--Roch obstructions over Z/4 for the remaining squarefree divisors."""
from functools import cache
from itertools import product, permutations
from snyder_sieve import CUSPS, MOD, shifts, torsion_class, monomials, projective, orbit, power, mul

@cache
def digits(n,a):
    return tuple(((a>>j)&1)+2*((a>>(n+j))&1) for j in range(n))

def pack(v):
    n=len(v)
    return sum((x&1)<<i | ((x>>1)&1)<<(n+i) for i,x in enumerate(v))

@cache
def times(n,a,b):
    x,y=digits(n,a),digits(n,b)
    z=[0]*(2*n-1)
    for i,aa in enumerate(x):
        for j,bb in enumerate(y): z[i+j]+=aa*bb
    for i in reversed(range(n,len(z))):
        for j in range(n):
            if MOD[n]>>j & 1: z[i-n+j]-=z[i]
    return pack(z[:n])

@cache
def pw(n,a,j):
    if not j:return 1
    v=pw(n,times(n,a,a),j//2)
    return times(n,a,v) if j%2 else v

def reduce_row(v,bas):
    for j,b in bas:
        c=v[j]
        if c:v=[(x-c*y)%4 for x,y in zip(v,b)]
    return v

def basis(rows):
    ans=[]
    for row in rows:
        v=reduce_row(row,ans); j=next((i for i,a in enumerate(v) if a%2),None)
        if j is not None:ans.append((j,[(a*v[j])%4 for a in v]))
    return ans

def nullspace(bas,width):
    ans=[];leads={j for j,_ in bas}
    for i in range(width):
        if i in leads:continue
        v=[int(i==k) for k in range(width)]
        for j,b in reversed(bas):v[j]=-sum(x*y for x,y in zip(v,b))%4
        ans.append(v)
    return ans

@cache
def xyz_lift(n,point,delta):
    c=max(i for i in range(3) if point[i])
    b=max(i for i in range(3) if i!=c and point[i]);a=3-b-c
    u=mul(n,point[a],power(n,point[c],-1)) | (delta<<n)
    value=list(-x for x in digits(n,pw(n,u,13)));value[0]-=1
    order=2*((1<<n)-1)
    w=pw(n,pack(value),pow(13,-1,order))
    xyz=[0]*3;xyz[a],xyz[b],xyz[c]=u,w,1
    return tuple(xyz),a,b

@cache
def evaluate(D,ds,M,perm,shift):
    mons=monomials(M);width=len(mons);rows=[]
    for cusp in range(3):
        up=shift[cusp]
        where=next((k for k,pt in enumerate(D) if pt[0]==1 and not pt[1][perm[cusp]]),None)
        if not up and where is None:continue
        c=max(i for i in range(3) if i!=perm[cusp]); b=3-perm[cusp]-c
        # At these cusps u is the zero coordinate and w = -1 + O(u^13).
        # Divisibility by u^up*(u-u0) imposes up jets at zero followed
        # by evaluation after the known factor u^up is divided out.
        jets=[[0]*width for _ in range(up+2)]
        for col,(i,j) in enumerate(mons):
            h=3*j//13;z=(13*i+j,3*j-13*h,M-13*i-4*j+13*h);k=z[cusp]
            if k<len(jets):jets[k][col]=(-1)**((i+h+z[perm.index(b)])%2)
        rows+=jets[:up]
        if where is not None:
            u=2*ds[where];rows.append([(x+u*y)%4 for x,y in zip(jets[up],jets[up+1])])
    for (n,pt),delta in zip(D,ds):
        if n==1:continue
        xyz,_,_=xyz_lift(n,pt,delta)
        cols=[]
        for i,j in mons:
            h=3*j//13
            exps=(13*i+j,3*j-13*h,M-13*i-4*j+13*h)
            val=1
            for k,t in zip(perm,exps):val=times(n,val,pw(n,xyz[k],t))
            cols.append(tuple((-1)**((i+h)%2)*x%4 for x in digits(n,val)))
        rows.extend(zip(*cols))
    bas=basis(rows)
    assert len(bas)==sum(shift)+sum(n for n,_ in D)
    return nullspace(bas,width)

@cache
def table(M):
    a=monomials(M); index={t:i for i,t in enumerate(monomials(2*M))}
    pairs=[]
    for r,j in a:
        row=[]
        for s,k in a:
            h,l=divmod(j+k,13);z=r+s+h
            row.append((index[z,l], index[z+1,l] if 3*(j+k)//13-3*j//13-3*k//13 else None))
        pairs.append(row)
    return pairs,len(index)

def multiply(M,a,b):
    pairs,L=table(M);out=[0]*L
    for i,x in enumerate(a):
        if not x:continue
        for j,y in enumerate(b):
            if not y:continue
            lo,hi=pairs[i][j];out[lo]+=x*y
            if hi is not None:out[hi]-=x*y
    return [x%4 for x in out]

def test(D,ds,flip,k):
    U,V=shifts()[k]
    counts=lambda vals:tuple(vals.count(c) for c in CUSPS)
    M=12+sum(n for n,_ in D)+len(U)
    perm=(1,0,2) if flip else (0,1,2)
    A=evaluate(D,ds,M,perm,counts(V));B=evaluate(D,ds,M,perm[1:]+perm[:1],counts(U))
    assert len(A)==len(B)==7
    L=basis([multiply(M,A[0],b) for b in B]);assert len(L)==len(B)
    eq=[]
    for a in A[1:]:
        eq.extend(list(map(list,zip(*(reduce_row(multiply(M,a,b),L) for b in B)))))
    ker=nullspace(basis(eq),len(B))
    assert len(ker)==1  # unique principal relation mod 2
    return all(sum(a*b for a,b in zip(r,ker[0]))%4==0 for r in eq)

def canonical(D):
    images=[]
    for perm in permutations(range(3)):
        img=[]
        for n,xyz in D:
            p=projective(n,tuple(xyz[i] for i in perm))
            img.append((n,min(orbit(n,p))))
        images.append(tuple(sorted(img)))
    return min(images)

def check(D):
    assert all(D.count(pt)==1 for pt in D)
    keys=[torsion_class(D,f) for f in (False,True)]
    hits=0
    for ds in product(*(range(1<<n) for n,p in D)):
        if all(test(D,ds,f,k) for f,k in zip((False,True),keys)):hits+=1
    assert hits==0
    return len(list(product(*(range(1<<n) for n,p in D))))
