"""Finite checks independent of the geometric and analytic arguments."""
from itertools import product, permutations
from math import gcd
from fractions import Fraction
if not __debug__:
    raise SystemExit("Use Python with assertions enabled.")

for g in range(4,10):
    best=Fraction(2*g,g+1)
    for v in product(range(4),repeat=g):
        rank=sum(bool(x) for x in v)+int(3 in v)
        count=sum(bin(x).count("1") for x in v)
        if not rank: continue
        assert Fraction(count,rank)<=best
        assert (Fraction(count,rank)==best)==all(x==3 for x in v)
    m=g-2
    assert (1-g)%m==(-1)%m
    for p in range(1,m+1):
        if gcd(m,p)>1: continue
        for a in [1,-1]:
            assert (sum((p*a-1)*k%m==0 for k in range(m))==m)==((p-a)%m==0)
print("CM critical subsets, sign and kernel fixed points through dimension 9 passed")
for n in range(1,6):
    total=0
    for perm in permutations(range(n)):
        for signs in product([-1,1],repeat=n):
            eligible=[v for v in product(range(2),repeat=n) if all(v[perm[i]]==v[i] for i in range(n))]
            trace=max(sum(signs[i]*v[i] for i in range(n) if perm[i]==i) for v in eligible)
            assert trace==sum(perm[i]==i and signs[i]==1 for i in range(n))
            total+=trace
    from math import factorial
    assert 2*total==2**n*factorial(n)
print("Signed Frobenius trace maximization and orbit average through five pairs passed")
