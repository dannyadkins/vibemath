"""Replay the rational-line extension of the symmetric-power sieve, one exponent per run."""

import argparse
from itertools import product
import json
from pathlib import Path
import sys

from flint import fmpz_poly, nmod_poly

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "twentynine"))
from large_orbit import distinguished_reduction
import selmer_sieve as sieve
from unit_sieve import hilbert_projection


def residue_section(prime, line):
    """Frobenius orbits on the line section over F_2, with multiplicities."""
    pivot = line.index(1)
    a, b = [i for i in range(3) if i != pivot]
    t = nmod_poly([0, 1], 2)
    equation = t**prime + 1 + (line[a] * t + line[b]) ** prime
    places = []
    factors = equation.factor()[1]
    assert sum(h.degree() * m for h, m in factors) == equation.degree()
    if equation.degree() < prime:
        coords = [0] * 3
        coords[a], coords[pivot] = 1, line[a]
        places.append(((1, tuple(coords)), prime - equation.degree()))
    for h, multiplicity in factors:
        n = h.degree()
        if n > prime // 2:
            continue
        field = sieve.field(n)

        def evaluate(u):
            value = 0
            for coefficient in reversed(h.coeffs()):
                value = field.product(value, u) ^ int(coefficient)
            return value

        x = next(u for u in range(1 << n) if evaluate(u) == 0)
        coords = [0] * 3
        coords[a], coords[b], coords[pivot] = x, 1, (line[a] * x) ^ line[b]
        inverse = field.power(next(z for z in reversed(coords) if z), -1)
        coords = tuple(field.product(z, inverse) for z in coords)
        orbit = {tuple(field.power(z, 2**i) for z in coords) for i in range(n)}
        assert len(orbit) == n
        places.append(((n, min(orbit)), multiplicity))
    assert len({pt for pt, m in places}) == len(places)
    return sorted(places)


def distinguished_section(prime):
    t = fmpz_poly([0, 1])
    power = 2 if prime % 6 == 1 else 1
    known = prime * t * (t - 1) * (t * t - t + 1) ** power
    residual, rem = divmod(t**prime + (1 - t) ** prime - 1, known)
    assert rem == 0 and residual.degree() == prime - 3 - 2 * power
    factors = residual.factor()[1]
    assert len(factors) == 1 and factors[0][1] == 1
    return residual.degree()


def axis_projection(prime, project):
    """Test the hyperelliptic image of every possible small axis sub-divisor."""
    g = prime // 2
    t = nmod_poly([0, 1], 2)
    degrees = sorted(
        h.degree() for h, m in (t**prime + 1).factor()[1] for _ in range(m)
    )
    expected = {41: [1, 20, 20], 43: [1, 14, 14, 14], 47: [1, 23, 23]}
    assert degrees == expected[prime]
    if prime == 41:
        assert len(sieve.basis([project(i) for i in (1, 2, 8)])) == 3
        H = {pow(2, i, 41) for i in range(20)}
        assert 3 not in H and 40 in H
        # Product of the two Gaussian periods, by additive convolution.
        pairs = [(a, b) for a in H for b in range(1, 41) if b not in H]
        assert [sum((a + b) % 41 == j for a, b in pairs) for j in range(41)] == [0] + [
            10
        ] * 40
        return
    for d in (14, 15) if prime == 43 else (23,):
        infinity = prime == 47
        pt = (1, -1, 0) if infinity else (1, 0, 0)
        dimension = d // 2 if infinity else 0
        for shallow in (True, False):
            cols = sieve.quotient_columns(pt, d, shallow)
            assert len(sieve.basis([project(v) for v in cols])) == d - dimension


def verify(prime):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(
        "Distinguished line residual degree", distinguished_section(prime), flush=True
    )
    if prime not in (31, 37, 41, 43, 47, 53, 59):
        return
    sieve.P = prime
    sieve.G = prime // 2
    direction = sieve.selmer_line() if prime == 31 else None
    if prime == 31:
        assert direction == 30766
        project = None
    else:
        units = json.loads((sieve.HERE / "virtual_units.json").read_text())
        project = hilbert_projection(prime, units[str(prime)])
    first = 14 if prime in (31, 43) else 16
    t = fmpz_poly([0, 1])
    for line in ((1, 0, 0), (1, 1, 0), (1, 1, 1)):
        if line == (1, 0, 0) and prime in (41, 43, 47):
            axis_projection(prime, project)
            continue
        if prime == 59 and line == (1, 1, 1):
            distinguished_reduction(sieve, project)
            continue
        section = residue_section(prime, line)
        counts = fmpz_poly([1])
        for (n, pt), m in section:
            counts *= sum(t ** (n * j) for j in range(m + 1))
        print("Reduced line", line, flush=True)
        # Ignore factors of degree larger than g and excess multiplicities.
        choices = [range(min(m, sieve.G // n) + 1) for (n, pt), m in section]
        disks = {d: [] for d in range(first, sieve.G + 1)}
        for mult in product(*choices):
            d = sum(j * pt[0] for j, (pt, _) in zip(mult, section))
            if d in disks:
                disks[d].append(
                    tuple((pt, j) for j, (pt, _) in zip(mult, section) if j)
                )
        for d, residues in disks.items():
            assert len(residues) == len(set(residues))
            assert not sieve.classify_disks(
                d, residues, int(counts[d]), direction, project=project
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "prime", type=int, choices=(11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59)
    )
    verify(parser.parse_args().prime)
