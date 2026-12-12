"""Check complete input matrices and rank drops against python-flint."""

from certificate import matrix, high_cusp
from pathlib import Path
import subprocess
import tempfile


def compare(exe, p):
    def run(*args):
        return subprocess.run(
            [exe, str(p), *args], check=True, text=True, capture_output=True
        ).stdout.splitlines()

    d = p - (6 if p % 6 == 5 else 8)
    rows = [list(map(int, row)) for row in matrix(p, d)]
    assert rows == [list(map(int, s.split())) for s in run("--matrix")]
    lines = run()
    for line in lines[1:]:
        _, _, l, h, rank, after = line.split()
        actual = high_cusp(p, d, rows, int(l), int(h))
        assert len(actual) == 1 and actual[0][3:] == (int(rank), int(after))
    print(p, len(rows), len(rows[0]), len(lines) - 1, "intervals agree", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "rank"
        subprocess.run(
            [
                "c++",
                "-O3",
                "-std=c++17",
                Path(__file__).with_name("fast_rank.cpp"),
                "-o",
                exe,
            ],
            check=True,
        )
        for p in [29, 83, 107, 127, 199]:
            compare(exe, p)
