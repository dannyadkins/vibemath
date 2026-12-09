"""Recover Fermat residue multiplicities of degree at most 64 from odd character moments."""

import argparse
import hashlib
import tarfile

from flint import fmpz, nmod_mat
from irregular_orbits import certificate

DEGREE = 64
SMALL_LIMIT = 1013


def defect_moments(p, d, missing):
    """Ordinary power moments when the sole missing test takes value one."""
    target = (missing - 3) // 2
    row = [1]
    values = []
    for i in range(2 * d + 1):
        rhs = int(i == target) - sum(a * s for a, s in zip(row, values))
        values.append(rhs * pow(row[-1], -1, p) % p)
        first = [0, *row]
        row = [
            (j + 1) * ((j + 1) * a - (4 * j + 2) * b) % p
            for j, (a, b) in enumerate(zip([*row, 0], first))
        ]
    return values


def check_exception(p, gaps, d=DEGREE):
    if min(gaps) > 2 * d + 1:
        return False
    selected = [j for j in gaps if j <= 4 * d + 3]
    assert p > 4 * d + 3 and len(selected) == 1, (p, selected)
    values = defect_moments(p, d, selected[0])
    size = d + 1
    matrix = nmod_mat([values[i : i + size] for i in range(size)], p)
    assert matrix.det() != 0, (p, selected[0])
    return True


def check_table(path):
    record_count = 0
    defects = []
    digest = hashlib.md5()
    with tarfile.open(path, "r|bz2") as archive:
        for member in archive:
            if member.name != "twobillion/indices.txt":
                continue
            data = archive.extractfile(member)
            tail = b""
            while block := data.read(2**20):
                digest.update(block)
                lines = (tail + block).split(b"\n")
                tail = lines.pop()
                record_count += len(lines)
                for line in lines:
                    if b" " not in line:
                        continue
                    p, *indices = map(int, line.split())
                    if p <= SMALL_LIMIT:
                        continue
                    if check_exception(p, [p - k for k in indices]):
                        defects.append(p)
            assert not tail
            break
    assert record_count == 105097564
    assert digest.hexdigest() == "1058f8add5f70c71d578c7cd87e00a7e"
    assert len(defects) == 73
    print(
        "Verified",
        record_count,
        "prime records and",
        len(defects),
        "Hankel determinants.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", help="The Hart–Harvey–Ong twobillion.tar.bz2 archive")
    args = parser.parse_args()

    for prime in range(11, SMALL_LIMIT + 1, 2):
        if fmpz(prime).is_prime():
            certificate(prime)
    check_table(args.table)
