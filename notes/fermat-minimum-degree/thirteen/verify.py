"""Reproduce the finite certificates for the exclusion of degrees 4 and 5."""
from collections import Counter
from itertools import combinations
from math import gcd
from cusp_log import analyze
from logmod import check as check_log
from modfour import canonical, check as check_modfour
from snyder_jets import divisors, rank
from snyder_sieve import projective, orbit, inventory, power, mul

def has_cyclic_fiber(D):
    for i,j,k in combinations(range(len(D)),3):
        T=[D[i],D[j],D[k]]
        if any(n!=1 for n,_ in T) or len(set(T))!=3:continue
        rest=[P for h,P in enumerate(D) if h not in (i,j,k)]
        if all(n<=2 for n,_ in rest):return True
    for i,(n,(x,y,z)) in enumerate(D):
        if n!=3 or any(h>2 for j,(h,_) in enumerate(D) if j!=i):continue
        vals=orbit(n,(x,y,z))
        if projective(n,(y,z,x)) in vals and projective(n,(y,z,x))!=(x,y,z):return True
    return False

def field_checks():
    for n in range(1,6):
        for x in range(1,1<<n):assert mul(n,x,power(n,x,-1))==1
        for _,(x,y,z) in inventory(n):
            assert power(n,x,13)^power(n,y,13)^power(n,z,13)==0
    # For n=3,6 count H(F_{3^n}) on its Kummer model.  Verify the
    # chosen generator of the coefficient ring has the full field order.
    def counts3(n,coeff,primitive):
        def digits(a):
            out=[]
            for _ in range(n):out.append(a%3);a//=3
            return out
        def integer(v):return sum((a%3)*3**i for i,a in enumerate(v[:n]))
        def times(a,b):
            c=[0]*(2*n)
            for i,x in enumerate(digits(a)):
                for j,y in enumerate(digits(b)):c[i+j]+=x*y
            for i in reversed(range(n,2*n)):
                for j,v in enumerate(coeff):c[i-n+j]-=c[i]*v
            return integer(c)
        def exp(a,k):
            r=1
            while k:
                if k&1:r=times(r,a)
                a=times(a,a);k//=2
            return r
        order=3**n-1
        # Finding an element of order 3^n-1 certifies that the quotient is a field.
        for g in range(primitive,3**n):
            if exp(g,order)==1 and all(exp(g,order//p)!=1 for p in (2,7,13) if order%p==0):break
        else:raise AssertionError('no primitive element')
        one=[1]+[0]*(n-1)
        count=1
        for a in range(3**n):
            b=integer([x-y for x,y in zip(one,digits(a))])
            u=times(a,exp(b,3))
            count+=1 if u==0 else (13 if exp(u,order//13)==1 else 0)
        return count
    pts=[4,10,counts3(3,[2,2,0],3),82,244,counts3(6,[1]*6,3)]
    assert pts==[4,10,55,82,244,913]
    sums=[0]+[3**n+1-v for n,v in enumerate(pts,1)]
    L=[1]
    for n in range(1,7):
        num=-sum(sums[j]*L[n-j] for j in range(1,n+1))
        assert num%n==0;L.append(num//n)
    size=sum(L)+sum(3**n*L[6-n] for n in range(1,7))
    assert size==1053 and gcd(65,size)==13

def main():
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    field_checks()
    A=(0,1,2);B=(1,0,2)
    for degree,expected in [(4,(16,9,3,3)),(5,(18,21,15,9))]:
        tally=Counter(); representatives=set()
        for D in divisors(degree):
            r=rank(D);pat=Counter(D)
            if all(n<=2 for n,_ in D) and r==degree:tally['one']+=1
            elif has_cyclic_fiber(D) and r==degree-1:tally['family']+=1
            elif max(n for n,_ in D)>=4:
                tally['mod4']+=1;representatives.add(canonical(D))
            else:
                assert all(pt[0]==1 for pt in pat) and max(pat.values())>=4 and r==degree-1
                tally['cusp']+=1
        actual=tuple(tally[k] for k in ('one','family','mod4','cusp'))
        assert actual==expected
        print('Degree',degree,'class counts',actual)
        for D in sorted(representatives):print('No lifts modulo 4:',D,check_modfour(D),'trials')
    for shape,row in [([(A,4)],2), ([(A,5)],2), ([(A,4),(B,1)],3)]:
        _,residual=analyze(shape,8,3)
        assert residual[row][4]*13==2
        assert all(x==0 for k,x in enumerate(residual[row]) if k!=4)
        check_log(shape)
    print('All degree-four and degree-five certificate checks passed.')

if __name__=='__main__':main()
