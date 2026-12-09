"""Classify rational effective divisors through degree seven on F_13."""

from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "twentynine"))
import selmer_sieve as sieve
from unit_sieve import hilbert_projection
from snyder_jets import forms


@cache
def snyder_columns(point, multiplicity):
    """Traces of the eight differential jets against each cluster digit."""
    n, xyz = point
    a, b, _ = sieve.chart(xyz)
    field = sieve.field(n)
    ring = sieve.JetRing(n, 2, multiplicity)
    x = ring.const(xyz[a])
    if multiplicity > 1:
        x = ring.add(x, ring.t)
    y = ring.pow(ring.add(ring.one, ring.pow(x, 13)), pow(13, -1, ring.exp))
    assert ring.at(y, 0) == xyz[b]

    def differential(weights):
        return ring.mul(ring.pow(x, weights[a] - 1),
                        ring.pow(y, (weights[b] - 13) % ring.exp))

    columns = [0] * (n * multiplicity)
    for bit, (first, second) in enumerate(forms()):
        diff = ring.add(differential(first), differential(second))
        for k in range(multiplicity):
            for j in range(n):
                value = field.product(1 << j, ring.at(diff, k))
                columns[n * k + j] |= field.traces[value] << bit
    return tuple(columns)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    sieve.P, sieve.G = 13, 6
    assert all(pow(2, n, 13) != 1 for n in range(1, 12))
    assert pow(2, 12, 13**2) != 1
    project = hilbert_projection(13, json.loads((HERE / "virtual_units.json").read_text()))
    directions = [v for v in range(1, 64) if project(v) == 0]
    assert directions == [54]
    w = directions[0]
    global_columns = [w << (6 * j) for j in range(3)]
    for degree in range(1, 8):
        remaining = sieve.check(degree, w)
        for divisor in remaining:
            dimension, padding = sieve.remove_permutation_fibers(divisor)
            assert all(point[0] <= 2 for point, _ in padding)
            for shallow in (True, False):
                columns = list(global_columns)
                for point, multiplicity in divisor:
                    hyperelliptic = sieve.columns(point, multiplicity, shallow)
                    snyder = snyder_columns(point, multiplicity)
                    columns.extend(h | (s << 18) for h, s in
                                   zip(hyperelliptic, snyder, strict=True))
                assert degree + 3 - len(sieve.basis(columns)) == dimension, divisor
        print(f"Degree {degree}: resolved all {len(remaining)} remaining disks.")


if __name__ == "__main__":
    verify()
