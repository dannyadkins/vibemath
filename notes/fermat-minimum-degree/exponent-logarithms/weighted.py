"""Eliminate the low exterior pairs by a weighted sum of unit symbols."""

from pathlib import Path
import subprocess
import tempfile
from flint import fmpz
from cauchy import series
from lifted_rank import coeffs


def compile_cpp(exe):
    subprocess.run(
        ["c++", "-std=c++17", "-O3", Path(__file__).with_suffix(".cpp"), "-o", exe],
        check=True,
    )


def factorials(p, inv):
    F, I = [1], [1]
    for i in range(1, p):
        F.append(i * F[-1] % p)
        I.append(inv[i] * I[-1] % p)
    return F, I


def values(exe, p, B, I, jobs):
    P = p - 1
    D = [-2 * B[i] * I[i] % p for i in range(0, P, 2)]
    data = " ".join(map(str, [p, *D, *jobs, 0])) + "\n"
    result = subprocess.run(
        [exe], input=data, text=True, stdout=subprocess.PIPE, check=True
    )
    out = {}
    for n, line in zip(jobs, result.stdout.splitlines(), strict=True):
        h, *v = map(int, line.split())
        assert h == n
        if not v:
            continue
        assert len(v) == (n - 4) // 4
        u = [0] * (p // 2)
        for a, x in zip(range(2, (n - 2) // 2, 2), v, strict=True):
            u[(P - a) // 2] = x
            u[(P - n + 2 + a) // 2] = -x % p
        out[n] = u
    return out


def compare(p, exe):
    from lifted import equations, families

    _, inv, B = series(p)
    P = p - 1
    F, I = factorials(p, inv)
    missing = [i for i in range(2, P, 2) if not B[i]]
    syms, _ = families(p, [P - i for i in missing])
    jobs = [n for n in range(8, P, 2) if n not in missing]
    rows = values(exe, p, B, I, jobs)
    for n, u in rows.items():
        row = coeffs(p, n, u, False, F, I, inv, B)
        ref, _ = equations(p, n, syms[: P - 2], False)
        assert row == ref, (p, n, row, ref)
    return len(jobs), len(rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "weighted"
        compile_cpp(exe)
        total = 0
        for p in range(11, 174, 2):
            if fmpz(p).is_prime():
                a, b = compare(p, exe)
                print(p, a, b, flush=True)
                total += b
        print("compared", total)
