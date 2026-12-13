"""Independent tests for the outputs of units.py. Python 3.9+."""
from math import isqrt,prod
from units import unit,adjust
if not __debug__:raise SystemExit('Enable assertions')


def rank(a,p):
    b=[v.copy() for v in a]
    k=0
    for j in range(len(b[0])):
        u=next((i for i in range(k,len(b)) if b[i][j]%p),None)
        if u is None:continue
        b[k],b[u]=b[u],b[k]
        inv=pow(b[k][j],-1,p)
        for i in range(k+1,len(b)):
            z=inv*b[i][j]%p
            if z:b[i]=[(v-z*w)%p for v,w in zip(b[i],b[k])]
        k+=1
    return k


def berlekamp(f,p):
    # Rows from successive shifts of X. Nullity of Frobenius minus
    # identity counts distinct irreducible factors. The derivative
    # resultant separately detects any repeated ones.
    n=len(f)-1
    v=[1]+[0]*(n-1)
    a=[]
    for i in range(n):
        row=v.copy()
        row[i]-=1
        a.append(row)
        for _ in range(p):
            u=v[-1]
            v=[(x-u*y)%p for x,y in zip([0]+v[:-1],f[:-1])]
    df=[(j*f[j])%p for j in range(1,n+1)]
    syl=[[0]*j+f+[0]*(n-2-j) for j in range(n-1)]
    syl+=[[0]*j+df+[0]*(n-1-j) for j in range(n)]
    assert rank(syl,p)==2*n-1
    return n-rank(a,p)


def discriminant_abs(f):
    n=len(f)-1
    df=[i*f[i] for i in range(1,n+1)]
    a=[[0]*j+f+[0]*(n-2-j) for j in range(n-1)]
    a+=[[0]*j+df+[0]*(n-1-j) for j in range(n)]
    den=1
    for i in range(2*n-2):
        k=next(j for j in range(i,len(a)) if a[j][i])
        a[i],a[k]=a[k],a[i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                a[j][k],r=divmod(a[i][i]*a[j][k]-a[i][k]*a[j][i],den)
                assert not r
        den=a[i][i]
    return abs(a[-1][-1])


def check(d,a=None):
    z=unit(d,a)
    f=z['coefficients']
    assert len(f)==d+1 and f[-1]==1 and f[0]==(-1)**d and sum(f)<0
    q=z['q']
    l=(d-1).bit_length()
    b=l*(a if a is not None else l.bit_length())
    assert 2**b<q<2**(b+1) and q>d
    if z['witness']:
        assert (((q-1)&-(q-1))**2>q and pow(z['witness'],(q-1)//2,q)==q-1)
    else:
        assert all(q%i for i in range(2,isqrt(q)+1))
    assert berlekamp(f,2)==1
    assert berlekamp(f,3)==2
    def root(x,t):
        return sum(c*pow(x,i,t) for i,c in enumerate(f))%t==0
    assert sum(root(x,3) for x in range(3))==(2 if d==2 else 1)
    tests=0
    ps=[p for p in range(5,l+1) if all(p%a for a in range(2,p))]
    for t in ps:
        for x in range(1,t):
            assert root(x,t)
            assert sum(i*c*pow(x,i-1,t) for i,c in enumerate(f) if i)%t
            tests+=1
    M=6*prod(ps)
    assert z['M']==M and 0<=z['j']<=d//2
    m=d//2
    # Shape and perturbation without reusing generator arithmetic.
    g=[0]*(d+1)
    for i in (0,m):
        for j in (0,m):
            g[i+j]+=(-1 if i else 1)*(-1 if j else 1)*((-1)**d)
            if d%2:g[i+j+1]+=(-1 if i else 1)*(-1 if j else 1)
    assert all((a-b)%q==0 for a,b in zip(f,g))
    c=[(a-b)//q for a,b in zip(f,g)]
    assert c[0]==c[-1]==0 and all(-M<=x<0 for x in c[2:-2])
    assert -M<=c[1]+z['j']*M<0 and -M<=c[-2]+3*d*M<0
    assert sum(map(abs,f))<=8+5*d*M*q
    assert 2*abs(f[-2])>sum(map(abs,f))
    # Multiplication in F_q[X]/(X^m-1) is circulant.
    v=[sum(c[i::m]) for i in range(m)]
    assert rank([[v[(j-i)%m] for j in range(m)] for i in range(m)],q)==m
    if d<=36:
        R=discriminant_abs(f)
        assert R!=0
        e=0
        while R%q==0:
            e+=1;R//=q
        assert e==m+d%2
    return tests,z['j']


def adversarial():
    # Prescribe C(z)/Mz successively equal to 0,1,...,m-1 on all
    # m-th roots of unity by inverse Fourier interpolation in F_q.
    for m,q in [(2,17),(4,17),(6,37),(12,97),(16,193),(32,257)]:
        roots=[i for i in range(1,q) if pow(i,m,q)==1]
        assert len(roots)==m
        M=6
        c=[0]*(2*m+1)
        for k in range(m):
            c[k+1]=sum(j*pow(z,-k,q) for j,z in enumerate(roots))*M*pow(m,-1,q)%q
        for j,z in enumerate(roots):
            assert sum(a*pow(z,i,q) for i,a in enumerate(c))%q==M*z*j%q
        step,final=adjust(2*m,q,M,c)
        assert step==m and final[1]==c[1]-M*m
        assert all(sum(a*pow(z,i,q) for i,a in enumerate(final))%q for z in roots)


if __name__=='__main__':
    adversarial()
    print('Six adversarial perturbations forced all m initial steps to fail, through m=32.')
    assert unit(2)['coefficients']==[1,-3,1]
    for d in (3,4,5,19,24,32,33,42,89):
        for a in range(2,(d-1).bit_length()+1):
            check(d,a)
    print('All schedule choices passed in nine degrees. Strict dominance checked exactly throughout.')
    candidates=list(range(3,73))+[81,96,107,127,128,129,135,144]
    results=[check(d) for d in candidates]
    print(len(candidates),'polynomials in degrees 3 to 72 and 81,96,107,127,128,129,135,144')
    print('Irreducible at 2, cycle type (1,d-1) at 3. Checked via Berlekamp and derivative resultants.')
    print(sum(x[0] for x in results),'nonzero simple prescribed roots at small auxiliary primes')
    print('All perturbation circulants invertible. Maximum adjustment step',max(x[1] for x in results))
    print('34 exact discriminants in degrees 3 through 36. Exponents m in even degree, m+1 in odd degree.')
    print('The tests do not evaluate adelic images or the determinant on a geometric cover.')
