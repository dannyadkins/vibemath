from itertools import product
from fractions import Fraction
from collections import deque

if not __debug__:
    raise RuntimeError("Run without -O")


def check(p):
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
        return d, (-b) % n, (-c) % n, a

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

    def comm(gens):
        S = {mul(mul(x, y), inv(mul(y, x))) for x in gens for y in gens}
        q = deque(S)
        while q:
            v = q.popleft()
            for g in gens:
                w = mul(mul(g, v), inv(g))
                if w not in S:
                    S.add(w)
                    q.append(w)
        return generate(list(S))

    def image(diag):
        gens = [
            (n - 1, 0, 0, n - 1),
            (1, 1, 0, 1),
            (1, 0, p, 1),
            (1 + p, 0, 0, 1 - p + n),
        ]
        if diag:
            h = next(
                i
                for i in range(2, p)
                if len({pow(i, j, p) for j in range(p - 1)}) == p - 1
            )
            gens.append((h, 0, 0, pow(h, -1, n)))
        G = generate(gens)
        C = comm(gens)
        assert C.issubset(G)
        index = Fraction(p**4 * (p * p - 1), len(G))
        ratio = Fraction(len(G), len(C)) / index
        if diag:
            assert index == p + 1 and ratio == Fraction(p - 1, p + 1)
        else:
            assert index == (p**2 - 1) // 2 and ratio == Fraction(4 * p**2, p**2 - 1)
        print(
            p,
            ("Borel" if diag else "center-unipotent"),
            len(G),
            len(C),
            index,
            ratio,
            flush=True,
        )

    image(False)
    image(True)


print("p subgroup |image| |commutator| index ratio", flush=True)
for p in [5, 7, 11, 13]:
    check(p)
