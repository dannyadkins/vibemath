"""Compare the integral recurrence with the inverse series in obstruction.py."""

from math import factorial
from pathlib import Path
import sys

from obstruction import graph
from flint import fmpz


def check(path, m=16000, p=65537):
    assert fmpz(p).is_prime() and p > m + 5
    G = graph(p, m + 5)
    V = [None, G, G**2, G**3]
    lines = Path(path).read_text().splitlines()
    assert lines[-1] == f"tested {m} {m-3}"
    assert len(lines) >= m + 5
    for line in lines[m + 4 : -1]:
        tag, s, rem = line.split()
        s, rem = int(s), int(rem)
        assert tag == "exception" and 4 <= s <= m and rem > 1
        factors = fmpz(rem).factor()
        for q, _ in factors:
            assert int(q) < 3 * s + 3 or int(q) % 6 != 5, (s, q)
        print("excluded", s, factors)
    scale = 1
    for i in range(1, m + 5):
        a, j, v = map(int, lines[i - 1].split())
        assert a == i and 1 <= j <= 3 and (i + j) % 3 == 0
        scale = scale * 3 * i % p
        assert v * 3**j * factorial(j) % p == int(V[j][i]) * scale % p, (i, j)
    print("matched", m + 4, "coefficients modulo", p)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(sys.argv[1], *map(int, sys.argv[2:]))
