"""Exhaust the two cuspidal power classes in a split prime field."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import chain
from pathlib import Path
import sys

from flint import fmpz, nmod_poly

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "twentynine"))
from cuspidal_descent import CUBE, CUSP, cusp_polynomial, quotient_equation


def scan(args):
    q, start, stop = args
    equation = quotient_equation()
    root = next(
        pow(a, (q - 1) // 29, q) for a in range(2, q) if pow(a, (q - 1) // 29, q) != 1
    )
    eta = [(pow(root, i, q) + pow(root, -i, q)) % q for i in range(1, 15)]
    targets = [
        [pow(cusp_polynomial(e, center), -(q - 1) // 29, q) for e in eta]
        for center in (CUSP, CUBE)
    ]
    columns = [
        nmod_poly(
            [sum(v for _, j, h, v in equation if j == a and h == k) for a in range(15)],
            q,
        )
        for k in range(10)
    ]
    allowed = [[], []]
    count = 0

    def record(point):
        nonlocal count
        count += 1
        first = [None, None]
        live = [True, True]
        for j, e in enumerate(eta):
            h = cusp_polynomial(e, point) % q
            if not h:
                continue
            value = pow(h, (q - 1) // 29, q)
            for i in (0, 1):
                v = value * targets[i][j] % q
                if first[i] is None:
                    first[i] = v
                elif v != first[i]:
                    live[i] = False
            if not any(live):
                return
        for i in (0, 1):
            if live[i]:
                allowed[i].append(point)

    if start == 0:
        record(CUSP)
        record(CUBE)
        axis = nmod_poly(
            [
                sum(v for i, j, h, v in equation if i == 0 and j + h == k)
                for k in range(16)
            ],
            q,
        )
        assert not axis.is_zero()
        for u, _ in axis.roots():
            if u:
                record((0, int(u), int(u)))
    for b in range(start, stop):
        row = nmod_poly([int(f(b)) for f in columns], q)
        assert not row.is_zero()
        for c, _ in row.roots():
            record((1, b, int(c)))
    return count, allowed


def verify(q, jobs):
    assert fmpz(q).is_prime() and q % 29 == 1 and jobs >= 1
    size = max(1000, q // (8 * jobs))
    ranges = [(q, i, min(q, i + size)) for i in range(0, q, size)]
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        blocks = list(pool.map(scan, ranges))
    out = [sorted(chain.from_iterable(s[k] for _, s in blocks)) for k in (0, 1)]
    count = sum(n for n, _ in blocks)
    if q == 16040191:
        assert count == 16085465
    print(q, "points", count, "allowed", out)
    assert out == [[CUSP], [CUBE]]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    verify(args.prime, args.jobs)
