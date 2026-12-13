"""Mixed-depth commutators, graph links, and hidden abelian characters."""

from itertools import product, permutations
from random import Random

if not __debug__:
    raise RuntimeError("This check requires assertions enabled.")


def mul(A, B, n):
    a, b, c, d = A
    e, f, g, h = B
    return (
        (a * e + b * g) % n,
        (a * f + b * h) % n,
        (c * e + d * g) % n,
        (c * f + d * h) % n,
    )


def inv(A, n):
    a, b, c, d = A
    s = pow(a * d - b * c, -1, n)
    return tuple(x * s % n for x in (d, -b, -c, a))


def com(A, B, n):
    return mul(mul(A, B, n), mul(inv(A, n), inv(B, n), n), n)


I = (1, 0, 0, 1)


def perturb(A, B, k, n):
    return tuple((a + k * b) % n for a, b in zip(A, B))


def sub(A, B, n):
    return tuple((a - b) % n for a, b in zip(A, B))


rng = Random(421476)


def sample(n):
    return tuple(rng.randrange(n) for _ in range(4))


count = 0
for p, c in product((2, 3, 5, 7, 11, 23), (0, 1, 3)):
    for t in range(12 * c + 32, 12 * c + 67):
        i, j, u = t // 2 - c, (t + 1) // 2, (5 * t + 3) // 4
        n = p**u
        assert i + j + c == t and u + 2 <= 2 * i + j and t + i >= u
        for _ in range(12):
            a, b = sample(n), sample(n)
            aa = perturb(I, a, p**i, n)
            bb = perturb(I, b, p**j, n)
            v = com(aa, bb, n)
            assert v == perturb(I, sub(mul(a, b, n), mul(b, a, n), n), p ** (i + j), n)
            assert v == com(
                perturb(aa, sample(n), p**t, n), perturb(bb, sample(n), p**t, n), n
            )
            count += 1
print(count, "matrix commutators with simultaneous input perturbations")
# Arbitrary scalar lifts. The commutator has twice the depth.
scalars = 0
for p, i in product((2, 3, 5, 11), (1, 2, 3, 7)):
    n = p ** (2 * i)
    for _ in range(120):
        # Use a common scalar on both diagonal entries.
        a, b = 1 + p * rng.randrange(n), 1 + p * rng.randrange(n)
        A = perturb(tuple(a * x for x in I), sample(n), p**i, n)
        B = perturb(tuple(b * x for x in I), sample(n), p**i, n)
        assert com(A, B, n) == I
        scalars += 1
print(scalars, "scalar-congruence pairs, doubled depth passed")
# H is the graph of sign. A test on S3 loses the arithmetic character.
S = list(permutations(range(3)))


def sign(s):
    return sum(s[i] > s[j] for i in range(3) for j in range(i + 1, 3)) % 2


def pp(a, b):
    return tuple(a[b[i]] for i in range(3))


def ip(a):
    return tuple(a.index(i) for i in range(3))


def pc(a, b):
    return pp(pp(a, b), ip(pp(b, a)))


H = {(s, sign(s)) for s in S}
D = {(s, 0) for s in S}
assert len(D & H) == 3 and {s for s, v in H} == set(S)
comm = {(pc(x, y), 0) for x, y in product(S, repeat=2)}
assert comm == D & H
print("Graph of sign. Geometric index two invisible in the first projection")
# A constant factor also contains eigenvalue one. The adjoint spectra of
# diagonal elements of SL2 give a proper divisibility test, even after powers.
for p in (101, 211, 503):
    for f in range(1, 6):
        vals = {(pow(t, 2 * f, p) + pow(t, -2 * f, p)) % p for t in range(1, p)}
        assert len(vals) > 1
        for fixed in vals:
            assert (
                sum(
                    (pow(t, 2 * f, p) + pow(t, -2 * f, p)) % p == fixed
                    for t in range(1, p)
                )
                <= 4 * f
            )
print(
    "The common unit eigenvalue fails to separate. Full divisibility separates in all examples"
)
