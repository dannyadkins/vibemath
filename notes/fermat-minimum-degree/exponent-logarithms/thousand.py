"""Check all exponents missing between 601 and 1000, and audit the coverage."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path
from flint import fmpz
import eleventh
import irregular_four
import ninth
import residue_test

HERE = Path(__file__).resolve().parent
EARLY = {11, 13, 17, 19, 23, 29, 31, 37}
OTHER = {
    "higher.md": set(eleventh.EXAMPLES),
    "irregular-four.md": set(irregular_four.EXAMPLES),
    "ninth.md": set(ninth.CLEARED),
    "residue-test.md": set(residue_test.EXACT),
}
PARTIAL = EARLY.union(*OTHER.values())
PRIMES = {p for p in range(11, 1000) if fmpz(p).is_prime()}
NEW = sorted(PRIMES - PARTIAL)


def audit():
    covered = EARLY.copy()
    for file, examples in {**OTHER, "thousand.md": set(NEW)}.items():
        table = (HERE / file).read_text().split("## Finite results\n")[-1]
        pairs = re.findall(r"^\| (\d+) \| (\d+) \|", table, re.M)
        assert len(pairs) == len(examples) and {int(p) for p, n in pairs} == examples
        assert all(int(n) == int(p) - (5 if int(p) % 6 == 5 else 7) for p, n in pairs)
        assert covered.isdisjoint(examples)
        covered.update(examples)
    assert len(NEW) == 49 and min(NEW) == 607
    assert covered == PRIMES and len(covered) == 164
    bounds = []
    for name in ("OrbitCertificates", "NinthCertificates", "HigherCertificates"):
        bounds.extend(
            int(x)
            for x in re.findall(
                r"theorem bound_(\d+)", (HERE / (name + ".lean")).read_text()
            )
        )
    assert sorted(bounds) == sorted(PRIMES - EARLY)
    print("Coverage checked", len(covered), len(bounds), "reduced input bounds")


def data(p):
    if p in (691, 877):
        return irregular_four.check(p)
    if p == 701:
        assert not irregular_four.exceptional(p)
    r = 3 if p == 619 else 2
    moves = eleventh.weights(p, r, 8)
    print("blocks", p, moves, flush=True)
    return moves


def run(skip_rank):
    audit()
    script = (HERE / "HigherCertificates.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        if not skip_rank:
            subprocess.run(
                ["c++", "-O3", "-std=c++17", HERE / "fast_rank.cpp", "-o", exe],
                check=True,
            )
        for p in NEW:
            moves = data(p)
            assert eleventh.statement(p, moves) in script
            if not skip_rank:
                residue_test.rank(exe, p, all_parameters=(p == 701))
    print("Weights checked", len(NEW), "ranks checked", 0 if skip_rank else len(NEW))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-rank", action="store_true")
    run(parser.parse_args().skip_rank)
