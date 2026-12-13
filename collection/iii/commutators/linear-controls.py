"""Verify the Cartan preimage calculation independently inside GL2 modulo p^2."""

from math import gcd
from itertools import product
from collections import deque
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run without -O")
for p in (2, 3, 5, 7, 11, 13):
    n = p * p
    I = (1, 0, 0, 1)

    def mul(A, B):
        a, b, c, d = A
        x, y, z, w = B
        return (
            (a * x + b * z) % n,
            (a * y + b * w) % n,
            (c * x + d * z) % n,
            (c * y + d * w) % n,
        )

    def inv(A):
        a, b, c, d = A
        t = pow(a * d - b * c, -1, n)
        return tuple(t * x % n for x in (d, -b, -c, a))

    def generate(gens):
        group = {I}
        queue = deque([I])
        while queue:
            v = queue.popleft()
            for g in gens:
                w = mul(v, g)
                if w not in group:
                    group.add(w)
                    queue.append(w)
        return group

    w = (
        1
        if p == 2
        else next(d for d in range(2, p) if pow(d, (p - 1) // 2, p) == p - 1)
    )

    def cart(a, b):
        return (a, w * b % n, b, (a + b) % n if p == 2 else a)

    def size(g):
        x = I
        for j in range(1, p * p):
            x = tuple(z % p for z in mul(g, x))
            if x == I:
                return j

    g = next(
        cart(a, b)
        for a, b in product(range(p), repeat=2)
        if a + b and size(cart(a, b)) == p * p - 1
    )
    ker = [tuple(x + p * int(i == j) for i, x in enumerate(I)) for j in range(4)]
    gens = [g] + ker
    C = generate([mul(mul(g, x), inv(mul(x, g))) for x in ker])
    assert all(mul(mul(t, c), inv(t)) in C for t in gens for c in C)
    assert len(C) == p * p
    if p <= 7:
        assert len(generate(gens)) == (p * p - 1) * p**4
    index = Fraction((p * p - 1) * (p * p - p) * p**4, (p * p - 1) * p**4)
    derived = Fraction((p * p - 1) * p**4, len(C))
    ratio = derived / index**2
    assert ratio == Fraction(p + 1, p - 1)
    print("p", p, "Cartan index", index, "derived index", derived, "ratio", ratio)
