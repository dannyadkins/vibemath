"""Replay the full-degree symmetry criterion on the Hart--Harvey--Ong table."""

import hashlib
from pathlib import Path
import argparse
from collections import Counter
import subprocess
import tempfile
from flint import fmpq, fmpz, nmod_mat

from irregular_index import upper

ROOT = Path(__file__).resolve().parent
DIGEST = "1058f8add5f70c71d578c7cd87e00a7e"


def check(p, indices):
    # Work with the extra harmonic column, retaining k=1.
    # Use successive finite differences for the left hand columns.
    gaps = [p - i for i in indices]
    if not gaps:
        return 0
    cols = []
    for k in range(1, min(47, (p - 3) // 2) + 1, 2):
        row = []
        for j in gaps:
            t = [0] + [pow(a, -j, p) for a in range(1, k + 2)]
            y = t[-1]
            while len(t) > 1:
                t = [(b - a) % p for a, b in zip(t, t[1:])]
            row.append((-t[0] - y) % p)
        row.append(sum(pow(i, -1, p) for i in range(1, k + 1)) % p)
        cols.append(row)
        if len(cols) < 1 + len(gaps):
            continue

        def tail(i):
            ans = []
            for j in gaps:
                if j > k:
                    continue
                z = upper(j, i)
                ans.append(z.numerator * pow(z.denominator, -1, p) % p)
            return ans

        A = nmod_mat([r + tail(2 * h + 1) for h, r in enumerate(cols)], p)
        if A.rank() == A.ncols():
            return k
    raise AssertionError((p, gaps))


def sample(path, exe):
    data = []
    counts = Counter()
    detail = []
    with path.open("rb") as src:
        for _ in range(100000):
            line = src.readline()
            p, *idx = map(int, line.split())
            if p <= 1013:
                assert fmpz(p).is_prime()
                assert idx == [
                    i
                    for i in range(2, p - 1, 2)
                    if fmpq.bernoulli(i).numerator % p == 0
                ]
            data.append(line)
            k = check(p, idx)
            counts[k] += 1
            if k:
                detail.append(f"rank {p} {k}")
    out = subprocess.check_output([exe, "--detail"], input=b"".join(data)).decode()
    assert [line for line in out.splitlines() if line.startswith("rank ")] == detail
    assert all(f"last {i} {n}" in out.splitlines() for i, n in counts.items() if i)
    print("sample compared", sorted(counts.items()), flush=True)


def replay(path, exe):
    d = hashlib.md5()
    with subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        with path.open("rb") as src:
            while b := src.read(2**20):
                proc.stdin.write(b)
                d.update(b)
        proc.stdin.close()
        out = proc.stdout.read().decode()
        assert proc.wait() == 0
    assert d.hexdigest() == DIGEST
    print("digest", d.hexdigest())
    print(out, end="")
    assert "records 105097564 " in out and " failed 0 final prime 2147483647" in out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", type=Path, help="path to the extracted indices.txt")
    ap.add_argument("--sample-only", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "test"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", str(ROOT / "irregular_table.cpp"), "-o", exe],
            check=True,
        )
        sample(args.path, exe)
        if not args.sample_only:
            replay(args.path, exe)
