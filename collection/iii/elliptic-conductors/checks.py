"""Exact arithmetic regressions for Conductors, Sections 2–4. No theorem prover."""

from fractions import Fraction as F
from itertools import product
import random

if not __debug__:
    raise RuntimeError("Enable assertions")


def test_parameters():
    delta = F(1, 6)
    b, eps, lam = F(73, 12), F(1, 888), F(145, 292)
    assert F(3, b) < lam < F(1, 2)
    assert 37 * (delta - eps) > b > 6
    assert 7 * (delta - eps) > 1
    assert 1 / (2 * (1 - lam)) < 1


def local_reduction(u, w, e):
    # u=v(x), w=v(x-1). v(1728)=0. Minimalize the short equation.
    a, b, D = u + w + 2 * e, u + 2 * w + 3 * e, 2 * u + 3 * w + 6 * e
    c = min(a // 4, b // 6)
    a, b, D = a - 4 * c, b - 6 * c, D - 12 * c
    assert a >= 0 and b >= 0 and D >= 0 and (a < 4 or b < 6)
    assert 3 * a - D == u and 2 * b - D == w
    return "good" if D == 0 else "mult" if a == 0 else "add"


def test_places():
    cnt = 0
    for i in range(501):
        for u, w in ((i, 0), (0, i), (-i, -i)):
            E = [local_reduction(u, w, e) for e in (0, 1)]
            allowed = u >= 0 and u % 3 == 0 and w % 2 == 0
            assert E.count("good") == int(allowed)
            if allowed:
                assert E[(u // 3 + w // 2) % 2] == "good"
            assert E.count("mult") == int(u < 0)
            assert E.count("add") == 2 - int(allowed) - int(u < 0)
            cnt += 1
    for j in (0, 1728):
        m = 6 if j == 0 else 4
        assert sum(0 < 12 * e // m < 12 for e in range(m)) == m - 1
    return cnt


def test_equation():
    for x in (F(-5, 7), F(1, 7), F(7, 2), F(19), F(27)):
        a, b = -3 * x * (x - 1), -2 * x * (x - 1) ** 2
        d = -16 * (4 * a**3 + 27 * b**2)
        assert d == 1728 * x * x * (x - 1) ** 3
        assert (-48 * a) ** 3 / d == 1728 * x
        assert (-864 * b) ** 2 / d == 1728 * (x - 1)


def test_weighted():
    R = random.Random(443)
    cases = 0
    for n in range(1, 10):
        for trial in range(12):
            A = [2 ** R.randrange(42) for i in range(n)]
            B = 0 if trial % 2 else 2 ** R.randrange(38)
            W = sum(A) + B
            mass = F(0)
            sub = [F(0) for i in A]
            for x in product((0, 1), repeat=n):
                T = B + sum(w * z for w, z in zip(A, x))
                if T * 10 > 4 * W:
                    continue
                z = F(1, 2 ** (n - sum(x)))
                mass += z
                for i, y in enumerate(x):
                    if not y:
                        sub[i] += 2 * z
            averaged = sum(p * z for p, z in zip(A, sub)) / sum(A)
            assert mass * F(3, 5) <= averaged / 2
            assert mass <= max(sub) * F(5, 6)
            cases += 1
    return cases


if __name__ == "__main__":
    test_parameters()
    test_equation()
    print(
        "PASS. Short-model identities, t=7 and 37 choices,",
        test_places(),
        "valuation pairs and",
        test_weighted(),
        "weighted recurrences.",
    )
