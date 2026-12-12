"""Check the prime-field root calculation for (110)."""

from pathlib import Path
from math import comb
import subprocess
import sys

from flint import fmpz


def primes(limit):
    return [p for p in range(11, limit + 1) if fmpz(p).is_prime()]


def check(line):
    p, d, roots, multiple = map(int, line.split())
    assert 11 <= p <= 10000 and fmpz(p).is_prime()
    assert d == p - 2 and 0 <= multiple <= roots <= d * d
    return p, d, roots, multiple


def compare(exe, p):
    proc = subprocess.run(
        [exe, str(p), "--roots"], text=True, capture_output=True, check=True
    )
    q, n, r, s = check(proc.stdout)
    assert q == p
    seen = [list(map(int, line.split())) for line in proc.stderr.splitlines()]
    ref = []
    for d in range(1, n + 1):
        c = [0] + [comb(d, a) * pow(a, d - 1, p) % p for a in range(1, d + 1)]
        for m in range(1, p - 1):
            if sum(y * pow(m, a, p) for a, y in enumerate(c)) % p:
                continue
            u = sum(a * y * pow(m, a - 1, p) for a, y in enumerate(c)) % p
            v = sum(a * (a - 1) * y * pow(m, a - 2, p) for a, y in enumerate(c)) % p
            assert u or v
            ref.append([d, m, u, v])
    assert sorted(seen) == ref and r == len(ref)
    assert s == sum(x[2] == 0 for x in ref)
    return n * n, r, s


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1] == "compare":
        rows = [compare(sys.argv[2], p) for p in primes(113)]
        print(len(rows), *(sum(t) for t in zip(*rows, strict=True)))
    elif sys.argv[1] == "audit":
        rows = [check(l) for l in Path(sys.argv[2]).read_text().splitlines()]
        assert [a[0] for a in rows] == primes(int(sys.argv[3]))
        print(len(rows), *(sum(t) for t in list(zip(*rows, strict=True))[1:]))
    else:
        for p in primes(int(sys.argv[2])):
            line = subprocess.check_output([sys.argv[1], str(p)], text=True)
            assert check(line)[0] == p
            print(line.strip(), flush=True)
