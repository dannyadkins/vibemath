"""Test the shifted coefficient at the first possible even jet."""

from flint import fmpz
from derivative import constants
from irregular_four import exceptional, setup
from ninth import inputs
from obstruction import graph


def test(p):
    bound = (p - 3) // 3
    _, syms, _, _ = setup(p, [])
    extra = inputs(p, extra=True)
    G = graph(p, bound + 7)
    powers = [None, G, G**2, G**3]
    hits = []
    missing = []
    count = 0
    for s in range(6, bound + 1, 2):
        assert s + 4 <= p // 2 - 3
        try:
            R = constants(p, s + 4, syms, extra)
        except AssertionError as err:
            if err.args != ((p, s + 4, 3),):
                raise
            missing.append(s)
        else:
            count += 1
            assert (R[3] + R[s + 1]) % p == 1
            if R[3] != 1:
                continue
            hits.append(s)

        def initial(t):
            k = 1 + (s + t - 1) % 3
            return int(powers[k][s + t + k])

        assert initial(-3) or initial(-1), (p, s)
        print("residual", p, s, initial(-3), initial(-1))
    print("checked", p, count, hits, missing, flush=True)
    return 1, count, len(hits), len(missing)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    totals = [0] * 4
    for p in range(47, 500, 6):
        if not fmpz(p).is_prime() or exceptional(p):
            continue
        totals = [x + y for x, y in zip(totals, test(p), strict=True)]
    print("totals", totals)
