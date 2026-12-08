"""Riemann–Roch and formal logarithm certificate for quadratic points on F_23."""

from itertools import product
from sections import JetRing, WEIGHTS, canonical_offset, field
from local17 import chart, PERMS
from verify17 import basis


def standard_disk_ranks(d, W):
    cusps = ((1, (0, 1, 1)), (1, (1, 0, 1)), (1, (1, 1, 0)), (2, (2, 3, 1)))
    for mult in product(*(range(d // n + 1) for n, _ in cusps)):
        if sum(mult) + mult[-1] != d:
            continue
        D = [(p, m) for p, m in zip(cusps, mult) if m]
        for shallow in (True, False):
            for delta in range(1, 1 << d):
                rows = [0] * 6
                bit = 0
                for (n, P), m in D:
                    r = JetRing(n, 2, 2 * m)
                    f = field(n)
                    a, b, c = chart(P)
                    x = r.add(r.const(P[a]), r.t)
                    y = r.pow(r.add(r.one, r.pow(x, 23)), pow(23, -1, r.exp))
                    z = [(delta >> (bit + n * j)) % (1 << n) for j in range(m)]
                    bit += n * m
                    for s, perm in enumerate(PERMS):
                        for i, weight in enumerate(WEIGHTS):
                            form = r.mul(
                                r.pow(x, weight[perm.index(a)] - 1),
                                r.pow(y, (weight[perm.index(b)] - 23) % r.exp),
                            )
                            t = 0
                            for j, u in enumerate(z, 1):
                                t ^= f.product(r.at(form, j - 1), u)
                                if shallow:
                                    t ^= f.product(r.at(form, 2 * j - 1), f.power(u, 2))
                            rows[s] ^= f.traces[t] << i
                yield mult, shallow, delta, len(basis([W] + rows))


def known_direction():
    Q = (1, -1, 1)
    assert canonical_offset(3, Q, 667, 1) == 1399
    W = canonical_offset(3, Q, 667, 2)
    assert W == 1789
    return W


def check():
    ranks = list(standard_disk_ranks(2, known_direction()))
    assert len(ranks) == 42 and min(row[-1] for row in ranks) >= 3
    print(
        "Exponent 23: 7 quadratic disks, two depths, 3 primitive digits each, all 42 tests pass."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    check()
