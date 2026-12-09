"""Frobenius depths and cyclotomic-unit characters used in the rank sieve."""

from math import comb
import numpy as np
from flint import fmpz, fq_default_ctx
from analytic29 import prime_generator
from hermitian_tate29 import FACTORS, P


def split_depths(q):
    assert fmpz(q).is_prime() and q % P == 1
    g = prime_generator(q)
    logs = np.empty(q, dtype=np.uint8)
    t = 1
    for i in range(q - 1):
        logs[t] = i % P
        t = t * g % q
    assert t == 1
    hist = {r: np.zeros(P, dtype=np.int64) for r in FACTORS}
    for start in range(2, q, 65536):
        stop = min(start + 65536, q)
        a = logs[start:stop].astype(np.int64)
        b = logs[q + 2 - stop : q + 2 - start][::-1].astype(np.int64)
        for r in FACTORS:
            hist[r] += np.bincount((a + r * b) % P, minlength=P)
    depths = []
    trace1 = trace2 = 0
    for bins in hist.values():
        assert sum(bins) == q - 2
        depths.append(
            next(
                k
                for k in range(1, P - 1)
                if sum(comb(i, k) * int(bins[i]) for i in range(k, P)) % P
            )
        )
        trace1 += q - 2 - P * int(bins[0])
        square = np.convolve(bins, bins)
        trace2 += P * int(square[::P].sum()) - (q - 2) ** 2
    return depths, q + 1 - trace1, q * q + 1 - trace2


def character(q, f, index):
    field = fq_default_ctx(q, f)
    n = (q**f - 1) // P
    z = next(
        (field(i) + field.gen()) ** n
        for i in range(1, q)
        if (field(i) + field.gen()) ** n not in (0, 1)
    )
    u = field.one()
    for i in range(1, P):
        u *= (1 - z**i) ** pow(i, -index, P)
    return next(j for j in range(P) if z**j == u**n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for q, h in [(59, 3), (1741, 5), (16040191, 9)]:
        depths, rational, quadratic = split_depths(q)
        assert depths == [h] * 4
        print(
            q,
            "Frobenius depths",
            depths,
            "rational points",
            rational,
            "quadratic places",
            (quadratic - rational) // 2,
            flush=True,
        )
        if q == 1741:
            assert (rational, (quadratic - rational) // 2) == (1630, 1499648)
        if q == 16040191:
            assert rational == 16085465
    for q, f, j in [(1741, 1, 4), (7, 7, 6), (16040191, 1, 8)]:
        value = character(q, f, P - 1 - j)
        assert value != 0
        print(q, "depth", j, "unit character digit", value, flush=True)
