"""Generate, validate and replay the degree-six quotient search at 47."""

from math import comb, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from binary import solve2
from power_classes import data, targets

p = 47
q = 283


def inputs():
    keep = solve2(p, 2, 6)
    f, F, z, *_ = data(p, q)
    assert f == 1 and q - 1 == 6 * p
    eta = [2] + [int(z**i + z ** (-i)) for i in range(1, 24)]
    assert len(set(eta)) == 24
    profiles = {}
    for idx, (key, v) in enumerate(targets(p, q).items()):
        if key[-1] != 6 or key not in keep:
            continue
        v0 = (-2 * sum(v)) % p
        a = [int(z ** (pow(6, -1, p) * b % p)) for b in [v0, *v]]
        profiles[idx] = a
    assert len(profiles) == 15
    return eta, profiles


def lines(eta, rows):
    return "".join(" ".join(map(str, [i, *eta, *v])) + "\n" for i, v in rows.items())


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    eta, profiles = inputs()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "check47"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", Path(__file__).with_suffix(".cpp"), "-o", exe],
            check=True,
        )
        # For each support size construct known polynomials with the first t
        # distinct cusp factors and 6-t standard sixth-root fibers.
        for t in range(7):
            expected = [pow(e - 1, 3 * (6 - t), q) for e in eta]
            raw = [
                v * prod(e - r for r in eta[:t]) % q or 1 for e, v in zip(eta, expected)
            ]
            result = subprocess.run(
                [exe, str(t), str(t)],
                input=lines(eta, {-1: raw}),
                capture_output=True,
                text=True,
                check=True,
            )
            ok = False
            for line in result.stdout.splitlines():
                i, degree, *pairs = map(int, line.split())
                if pairs[::2] != list(range(t, 24)):
                    continue
                if all(
                    (x * expected[t] - pairs[1] * expected[j]) % q == 0
                    for j, x in zip(pairs[::2], pairs[1::2])
                ):
                    ok = True
            assert ok, t
            print("Recovered control with", t, "vanishing evaluations.", flush=True)
        if "--controls-only" in sys.argv:
            return
        full = lines(eta, profiles)
        if "--write-input" in sys.argv:
            Path(sys.argv[sys.argv.index("--write-input") + 1]).write_text(full)
            return
        for i, v in profiles.items():
            result = subprocess.run(
                [exe],
                input=lines(eta, {i: v}),
                capture_output=True,
                text=True,
                check=True,
            )
            assert not result.stdout
            logs = [list(map(int, line.split())) for line in result.stderr.splitlines()]
            assert len(logs) == 7
            for t, row in enumerate(logs):
                idx, s, supports, hits, checked, accepted = row
                assert (idx, s, supports, accepted) == (i, t, comb(24, t), 0)
                assert hits >= checked
            print(i, [row[4] for row in logs], flush=True)


if __name__ == "__main__":
    main()
