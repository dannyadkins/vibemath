"""Exercise the rational trace and geometric jet steps on a nonreduced example.
The algebra is Q[T]/(((T^2-3)^2 - 8)^2).  The moving parameter is X=3+h.
No numerical transcendence oracles are used.
"""

from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def inv(x):
    n = x[0] * x[0] - 2 * x[1] * x[1]
    return (Q(x[0], n), Q(-x[1], n))


zero = (0, 0)
one = (1, 0)


def rref(A):
    a = [row.copy() for row in A]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        pos = next((i for i in range(k, len(a)) if a[i][j] != zero), None)
        if pos is None:
            continue
        a[pos], a[k] = a[k], a[pos]
        c = inv(a[k][j])
        a[k] = [mul(x, c) for x in a[k]]
        for i in range(len(a)):
            if a[i][j] != zero and i != k:
                c = neg(a[i][j])
                a[i] = [add(x, mul(c, y)) for x, y in zip(a[i], a[k])]
        pivots.append(j)
    return a, pivots


def times_t(y):
    # minimal polynomial of the nonreduced generator
    return [x - y[-1] * p for x, p in zip([0] + y[:-1], (1, 0, -12, 0, 38, 0, -12, 0))]


M = [[int(i == j) for i in range(8)] for j in range(8)]
tr = []
for i in range(16):
    tr.append((sum(M[j][j] for j in range(8)), 0))
    M = list(map(times_t, M))
assert len(rref([[tr[i + j] for j in range(8)] for i in range(8)])[1]) == 4
a, p = rref([[tr[i + j] for j in range(5)] for i in range(4)])
assert p == list(range(4)) and [neg(row[-1]) for row in a] == [
    (1, 0),
    zero,
    (-6, 0),
    zero,
]
print("Trace on dimension eight recovers the four reduced points and T^4-6T^2+1")
N = 2 * 4**2


def series_mul(a, b):
    c = [zero] * (N + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b[: N + 1 - i]):
            c[i + j] = add(c[i + j], mul(x, y))
    return c


for a, b in product([-1, 1], repeat=2):
    alpha = (a, b)
    t = [alpha] + [zero] * N
    for j in range(1, N + 1):
        t[j] = mul(
            inv(mul((2, 0), alpha)),
            add(one if j == 1 else zero, neg(series_mul(t, t)[j])),
        )
    t2 = series_mul(t, t)
    assert t2 == [(3, 2 * a * b), one] + [zero] * (N - 1)
    u = [one] + [zero] * N
    h = [zero, one] + [zero] * (N - 1)
    # monomials 1,h,T,h²,hT,T²
    A, piv = rref(list(map(list, zip(u, h, t, series_mul(h, h), series_mul(h, t), t2))))
    assert piv == list(range(5))
    assert [r[-1] for r in A[:5]] == [(3, 2 * a * b), one, zero, zero, zero]
print(
    "Four simple jets through order 32 give both conjugate components over Q(sqrt(2))"
)
