"""Exact checks of the cut polynomial and integral interpolation. Python 3.11."""
from itertools import permutations, product
from math import comb, factorial, prod


def cut_test(x):
    n = len(x)
    factors = [[prod(a*a - b*c for c in x) for b in x] for a in x]
    total = 0
    for s in range(1, (1 << n) - 1):
        total += prod(factors[i][j] for i in range(n) for j in range(n)
                      if (s >> i ^ s >> j) & 1)
    return total


for g in range(2, 6):
    for a, b in product(range(-2, 3), repeat=2):
        xs = [a**(2*g-1-i) * b**i for i in range(2*g)]
        assert cut_test(xs) == 0
    assert cut_test([2, 1]*g) == 2 * 18**(g**3)
print("Cut polynomial checked on 100 progressions and four two-valued spectra.")


def symmetric_cube(a, b, c, d):
    # Columns are the coefficients of (aX+cY)^(3-j) (bX+dY)^j.
    return [[sum(comb(3-j, u) * comb(j, v) * a**(3-j-u) * c**u * b**(j-v) * d**v
                 for u in range(4-j) for v in range(j+1) if u+v == i)
             for j in range(4)] for i in range(4)]


perms = [(s, (-1)**sum(s[i] > s[j] for i in range(4) for j in range(i+1, 4)))
         for s in permutations(range(4))]


def char_value(m, t):
    return sum(sign * prod(t*(i == s[i]) - m[i][s[i]] for i in range(4))
               for s, sign in perms)


def companion(s, z, m):
    # The ring (Z/m)[u]/(u^2-su+z) includes the base ring, even for a double root.
    zero, one = (0, 0), (1, 0)

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c-z*b*d) % m, (a*d+b*c+s*b*d) % m)

    def sub(x, y):
        return ((x[0]-y[0]) % m, (x[1]-y[1]) % m)

    def times(xs):
        y = one
        for v in xs:
            y = mul(y, v)
        return y

    u, v = (0, 1), (s, m-1)
    roots = [times([u]*(3-i)+[v]*i) for i in range(4)]
    for mask in range(1, 15):
        assert times(sub(mul(x, x), mul(y, w))
                     for i, x in enumerate(roots) for j, y in enumerate(roots)
                     if (mask >> i ^ mask >> j) & 1 for w in roots) == zero
    # (X-u^3)(X-v^3)(X-zu)(X-zv)
    return lambda t: (t*t - (s**3-3*z*s)*t + z**3)*(t*t-z*s*t+z**3)


count = 0
for m in (4, 5, 8, 9):
    expected = {(s,z): companion(s,z,m) for s,z in product(range(m), repeat=2)}
    for a,b,c,d in product(range(m),repeat=4):
        matrix = symmetric_cube(a,b,c,d)
        f = expected[(a+d) % m, (a*d-b*c) % m]
        # A direct check of characteristic polynomial values at every residue.
        assert all((char_value(matrix,t)-f(t)) % m == 0 for t in range(m))
        count += 1
print(f"Checked {count} symmetric cubes modulo 4, 5, 8 and 9, including singular inputs.")


def order(x, p):
    assert x
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


for p in (2, 3, 5, 7):
    q = 1 + (4 if p == 2 else p)
    for r in range(1, 10):
        # A monic polynomial can have orbit values of high valuation.
        # The largest projector denominator detects the exact loss here.
        den = [prod(q**i-q**j for j in range(r+1) if i != j) for i in range(r+1)]
        loss = max(order(x,p) for x in den)
        assert loss == r*order(q-1,p) + order(factorial(r),p)
        assert min(order(prod(q**i-q**j for j in range(r)),p)
                   for i in range(r,r+30)) == loss
print("The largest projector denominator is attained in 36 interpolation examples.")
