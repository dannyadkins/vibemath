"""Exact polynomial certificates, independent of any Diophantine oracle.

Case study: the universal family of monic degree-n polynomials in one
variable. Encode n+1 distinct roots by adjoining the inverse of their
Vandermonde. Cofactor expansion in the final column proves 1 is in the
ideal. The code uses monomials as sorted lists of variable names.
"""
from math import factorial
from itertools import combinations
from collections import defaultdict

ONE = {(): 1}

def var(s):
    return {(s,): 1}

def add(*args):
    result = defaultdict(int)
    for a in args:
        for u, v in a.items():
            result[u] += v
    return {u:v for u,v in result.items() if v}

def times(*args):
    result = ONE
    for a in args:
        nxt = defaultdict(int)
        for u,v in result.items():
            for s,t in a.items():
                nxt[tuple(sorted(u+s))] += v*t
        result = {u:v for u,v in nxt.items() if v}
    return result

def negative(a):
    return {u:-v for u,v in a.items()}

def vand(xs):
    return times(*(add(y,negative(x)) for x,y in combinations(xs,2)))

def test(n):
    xs = [var("x"+str(i)) for i in range(n+1)]
    def polynomial(x):
        coeff = [var("a"+str(j)) for j in range(n)] + [ONE]
        return add(*(times(c,*([x]*j)) for j,c in enumerate(coeff)))
    d = vand(xs)
    assert len(d)==factorial(n+1)
    z = var("inverse")
    tests = [polynomial(x) for x in xs] + [add(times(z,d),negative(ONE))]
    coeffs = [times(z, vand(xs[:i]+xs[i+1:]), ONE if (i+n)%2==0 else negative(ONE))
              for i in range(n+1)] + [negative(ONE)]
    terms = [times(c,f) for c,f in zip(coeffs,tests)]
    assert add(*terms)==ONE
    # Deleting any equation or reversing the final sign must fail.
    for i in range(len(terms)):
        assert add(*(terms[:i]+terms[i+1:]))!=ONE
    assert add(*(terms[:-1]+[negative(terms[-1])]))!=ONE
    print("degree",n,"equations",len(tests),"Vandermonde terms",len(d),
          "certificate and",len(terms)+1,"negative controls passed")

if __name__=="__main__":
    if not __debug__: raise SystemExit("Enable assertions")
    for n in range(1,7): test(n)
