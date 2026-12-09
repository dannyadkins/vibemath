"""Enumerate conjugate pairs using a degree-18 norm polynomial over F_q."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement
from pathlib import Path
import sys

import numpy as np
from flint import fmpz, nmod_poly

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "twentynine"))
from cuspidal_descent import (
    CUBE,
    CUSP,
    cusp_polynomial,
    prime_field_points,
    quotient_equation,
)


class Quadratic:
    def __init__(self, q):
        self.q = q
        self.D = next(i for i in range(2, q) if pow(i, (q - 1) // 2, q) != 1)
        self.square = {i * i % q: i for i in range(q)}
        self.x = nmod_poly([0, 1], q)
        if q % 29 != 1:
            return
        root = next(
            pow(i, (q - 1) // 29, q)
            for i in range(2, q)
            if pow(i, (q - 1) // 29, q) != 1
        )
        self.eta = [(pow(root, k, q) + pow(root, -k, q)) % q for k in range(1, 15)]
        self.character = [pow(i, (q - 1) // 29, q) for i in range(q)]
        self.targets = [
            [
                self.character[cusp_polynomial(e, left) * cusp_polynomial(e, right) % q]
                for e in self.eta
            ]
            for left, right in ((CUSP, CUSP), (CUSP, CUBE), (CUBE, CUBE))
        ]

    def mul(self, a, b):
        q = self.q
        return ((a % q) * (b % q) + self.D * (a // q) * (b // q)) % q + q * (
            ((a % q) * (b // q) + (a // q) * (b % q)) % q
        )

    def evaluate(self, u, v, x):
        q = self.q
        a, b = x % q, x // q
        r = s = 0
        for i, j in reversed(list(zip(u, v))):
            r, s = (r * a + self.D * s * b + i) % q, (r * b + s * a + j) % q
        return r + q * s

    def roots(self, u, v):
        q = self.q
        f, g = nmod_poly(u, q), nmod_poly(v, q)
        norm = f * f - self.D * g * g
        assert not norm.is_zero()
        if norm.degree() <= 0:
            return
        small = norm.gcd(self.x.pow_mod(q * q, norm) - self.x)
        for poly, _ in small.factor()[1]:
            if poly.degree() == 1:
                roots = [-int(poly[0]) % q]
            else:
                assert poly.degree() == 2 and poly[2] == 1
                linear, constant = int(poly[1]), int(poly[0])
                delta = (linear * linear - 4 * constant) % q
                assert delta not in self.square
                b = self.square[delta * pow(self.D, -1, q) % q] * ((q + 1) // 2) % q
                a = -linear * ((q + 1) // 2) % q
                roots = [a + q * b, a + q * (q - b)]
            for z in roots:
                if self.evaluate(u, v, z) == 0:
                    yield z

    def passes(self, key):
        q = self.q
        first = next(i for i, v in enumerate(key) if v)
        return [
            k
            for k, ref in enumerate(self.targets)
            if all(
                not v or (v * ref[first] - key[first] * ref[i]) % q == 0
                for i, v in enumerate(key)
            )
        ]

    def quadratic_passes(self, s, b, c):
        q = self.q
        b2, c2, bc = self.mul(b, b), self.mul(c, c), self.mul(b, c)
        b3 = self.mul(b2, b)
        first = [None] * 3
        live = [True] * 3
        for i, e in enumerate(self.eta):
            terms = [
                (e - 2, s * c),
                (e - 2, b3),
                (s, b2),
                (s * (e**2 - 5 * e + 4), bc),
                ((e - 1) ** 3, c2),
            ]
            r = sum(k * (x % q) for k, x in terms) % q
            j = sum(k * (x // q) for k, x in terms) % q
            n = (r * r - self.D * j * j) % q
            if n == 0:
                continue
            value = self.character[n]
            for k in range(3):
                ref = self.targets[k][i]
                if first[k] is None:
                    first[k] = value, ref
                elif (value * first[k][1] - ref * first[k][0]) % q:
                    live[k] = False
            if not any(live):
                break
        return [k for k in range(3) if live[k]]


def quadratic_places(F, begin, end):
    q = F.q
    equation = quotient_equation()
    coeff = np.zeros((15, 10), dtype=np.int64)
    for _, j, h, v in equation:
        coeff[j, h] = v % q
    if begin == 0:
        axis = [
            sum(v for i, j, h, v in equation if i == 0 and j + h == k) % q
            for k in range(16)
        ]
        for x in F.roots(axis, [0] * 16):
            if 0 < x // q <= q // 2:
                yield 0, x, x
    a = np.arange(q, dtype=np.int64)
    for j in range(begin, end):
        re = np.zeros((q, 15), dtype=np.int64)
        im = re.copy()
        re[:, 0] = 1
        for k in range(1, 15):
            r, s = re[:, k - 1], im[:, k - 1]
            re[:, k] = (r * a + F.D * s * j) % q
            im[:, k] = (r * j + s * a) % q
        real = (re @ coeff % q).tolist()
        imag = (im @ coeff % q).tolist()
        for i in range(q):
            for c in F.roots(real[i], imag[i]):
                if j or 0 < c // q <= q // 2:
                    yield 1, i + q * j, c


def scan(args):
    q, begin, end = args
    F = Quadratic(q)
    count = 0
    out = [[], [], []]
    for pt in quadratic_places(F, begin, end):
        count += 1
        for k in F.quadratic_passes(*pt):
            out[k].append(pt)
    return count, out


def verify(q, jobs):
    assert fmpz(q).is_prime() and q % 29 == 1 and jobs > 0
    F = Quadratic(q)
    points = list(prime_field_points(q, quotient_equation()))
    digits = [[F.character[cusp_polynomial(e, pt) % q] for e in F.eta] for pt in points]
    out = [[], [], []]
    for i, j in combinations_with_replacement(range(len(points)), 2):
        key = [a * b % q for a, b in zip(digits[i], digits[j])]
        for k in F.passes(key):
            out[k].append((points[i], points[j]))
    expected = [[(CUSP, CUSP)], [(CUSP, CUBE)], [(CUBE, CUBE)]]
    assert out == expected, out
    stop = 1 + q // 2
    size = max(1, stop // (jobs * 8))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        blocks = list(
            pool.map(scan, [(q, j, min(stop, j + size)) for j in range(0, stop, size)])
        )
    total = sum(n for n, _ in blocks)
    exceptions = [row for _, rows in blocks for row in rows if row]
    assert not exceptions, exceptions
    if q == 1741:
        assert (len(points), total) == (1630, 1499648)
    print(
        q, "rational points", len(points), "quadratic places", total, "survivors", out
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    verify(args.prime, args.jobs)
