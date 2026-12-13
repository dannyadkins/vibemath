"""Exact tests of the construction and its local certificates. No external packages."""
from math import factorial, prod
from pisot import polynomial

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")


def evaluate(f, a, m):
    return sum(c * pow(a, j, m) for j, c in f.items()) % m


def check(d, b):
    ell, f = polynomial(d, b)
    bound = min(d, 2**b)
    cap = lambda i: (2*i + 3) * factorial(i)
    assert ell <= d // 2 and (ell == 0 or cap(ell) <= bound)
    assert ell == d // 2 or cap(ell + 1) > bound
    assert f[d] == f[0] == 1 and f[d-1] == -cap(ell)
    assert all(0 <= j <= d for j in f)
    assert sum(abs(c) for j, c in f.items() if j != d-1) < -f[d-1]
    assert sum(f.values()) < 0
    primes = [p for p in range(2, ell+1) if all(p % i for i in range(2, p))]
    assert all(1 <= j <= 2*ell-2 and 0 < f[j] < prod(primes)
               for j in f if j not in (0, d-1, d))
    derivative = {j-1: j*c for j, c in f.items() if j}
    count = 0
    for p in primes:
        for a in range(1, p):
            assert evaluate(f, a, p) == 0
            assert evaluate(derivative, a, p) == pow(a, -1, p)
            # Lift by enumerating the next digit, independently of the derivative.
            u = a
            for i in range(1, 4):
                u, = [x for x in range(u, p**(i+1), p**i)
                      if evaluate(f, x, p**(i+1)) == 0]
            count += 1
    return count


assert polynomial(120, 7) == (3, {0: 1, 1: 3, 2: 3, 4: 4, 119: -54, 120: 1})
cases = {(d, b) for d in range(2, 301) for b in (1, 3, 4, 6, 8, 10)}
for i in range(2, 20):
    a = (2*i + 3) * factorial(i)
    cases.update((d, b) for d in (a-1, a, a+1) for b in (a.bit_length()-1, a.bit_length()))
total = sum(check(*case) for case in sorted(cases))
print(len(cases), "degree and height parameter pairs")
print(total, "simple roots checked and lifted uniquely modulo p^4")
print("Degree 120 example and both sides of the cutoff changes passed.")
