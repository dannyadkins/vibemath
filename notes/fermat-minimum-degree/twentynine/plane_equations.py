"""Plane equation degrees for the degree-16 and degree-18 disks at exponent 29."""

from collections import Counter
from functools import cache
from pathlib import Path
import sys

from inert_character import matches
from subgroup_disks import classify, sieve

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "conic-exclusion"))
from standard_contact import ordered_rank


@cache
def binary_rows(place, multiplicity, degree):
    n, xyz = place
    ring = sieve.JetRing(n, 2, multiplicity)
    a, b, _ = sieve.chart(xyz)
    x = ring.const(xyz[a])
    if multiplicity > 1:
        x = ring.add(x, ring.t)
    unit_exponent = (2**n - 1) * (1 << (multiplicity - 1).bit_length())
    y = ring.pow(ring.add(ring.one, ring.pow(x, 29)), pow(29, -1, unit_exponent))
    assert ring.at(y, 0) == xyz[b]
    rows = []
    for i in range(degree + 1):
        for j in range(degree - i + 1):
            exponents = (i, j, degree - i - j)
            value = ring.mul(ring.pow(x, exponents[a]), ring.pow(y, exponents[b]))
            rows.append(sum(ring.at(value, k) << (n * k) for k in range(multiplicity)))
    return rows


def binary_rank(divisor, degree):
    rows = [0] * ((degree + 1) * (degree + 2) // 2)
    for place, multiplicity in divisor:
        width = place[0] * multiplicity
        rows = [(left << width) | right for left, right in
                zip(rows, binary_rows(place, multiplicity, degree))]
    return len(sieve.basis(rows))


@cache
def odd_rank(a, b, m, degree):
    return ordered_rank(59, (a, a, 2*m), b, degree)


def standard_disk(k, a, b, m):
    result = {}
    for j in range(3):
        xyz = tuple(int(i != j) for i in range(3))
        multiplicity = 2*m if k == j else a
        if multiplicity:
            result[(1, xyz)] = multiplicity
    if b:
        result[(2, (2, 3, 1))] = b
    return result


def verify(degree, direction):
    counts = Counter()
    for divisor in sieve.check(degree, direction):
        if degree == 18 and classify(divisor, degree, direction) == "excluded":
            continue
        patterns = matches(divisor)
        for order in (2, 3, 4):
            dim = (order + 1)*(order + 2)//2
            if not patterns or binary_rank(divisor, order) == dim:
                continue
            allowed = [(k, a, b, m) for k, a, b, m in patterns if odd_rank(a, b, m, order) < dim]
            if not allowed:
                continue
            counts[order] += 1
            if order == 2 or (degree == 16 and order == 3):
                assert len(allowed) == 1
                k, a, b, m = allowed[0]
                assert (a, b, m) in (
                    {(0, 0, 8)} if degree == 16 else {(0, 0, 9), (1, 0, 8), (0, 1, 8)}
                )
                assert dict(divisor) == standard_disk(k, a, b, m)
    assert counts == ({2: 3, 3: 3, 4: 24} if degree == 16 else {2: 9, 3: 21, 4: 82})
    if degree == 18:
        assert all(odd_rank(2*m, 9-3*m, m, 2) == 6 for m in range(4))
    print("Degree", degree, "disks allowing a plane relation:", dict(sorted(counts.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    direction = sieve.selmer_line()
    for degree in (16, 18):
        verify(degree, direction)
