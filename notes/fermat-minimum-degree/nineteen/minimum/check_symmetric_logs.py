"""Cross-check the symmetric integrals by Newton recurrence in the unramified ring."""

import numpy as np
from flint import nmod_poly
from formal_logs import jets, pol, ev, weights, trace, C0, C1, T, A, B, v2
from hermitian import MODULI
from quartic_centers import origins
from random import Random


def direct(P, m, k, h, s, z, origin):
    n = P[0]
    N = m * (2 * h + 3)
    M = 1 << (h + s + N.bit_length())
    md = 1 << h
    red = nmod_poly([(MODULI[n] >> i) & 1 for i in range(n + 1)], M)
    theta_trace = trace(n)
    C = [None] + [
        nmod_poly([int(v) << s for v in z[i * n : i * n + n]], M) for i in range(m)
    ]
    sums = [nmod_poly([m], M)]
    for j in range(1, N + 1):
        pwr = nmod_poly([], M)
        for t in range(1, min(m, j - 1) + 1):
            pwr -= (C[t] * sums[j - t]) % red
        if j <= m:
            pwr -= j * C[j]
        sums.append(pwr)
    # The jets themselves need just h bits after division of the power sums.
    ff = jets(P, N, md, k, origin)
    result = []
    for fs in ff:
        total = 0
        for j, b in enumerate(fs, 1):
            v = (nmod_poly([int(t) for t in b], M) * sums[j]) % red
            tr = sum(int(v[i]) * theta_trace[i] for i in range(n))
            shift = v2(j) + s
            assert not tr % (1 << shift)
            total += (tr >> shift) * pow(j >> v2(j), -1, md)
        result.append(total % md)
    return result


def check():
    rng = Random(19)
    for P, m in ((C0, 7), (C1, 4), (T, 3), (A, 1), (B, 1)):
        for k in (2, 7):
            for h, s in ((7, 1), (7, 2), (9, 1), (7, 8)):
                origin = origins(9)[0].get(P)
                z = np.array([rng.randrange(1 << h) for _ in range(P[0] * m)])
                a = ev(pol(P, m, k, h, s, origin), z, len(weights(k)), 1 << h)
                b = direct(P, m, k, h, s, z, origin)
                assert list(a) == b, (P, m, k, h, s, a, b)
    print(
        "Independent Newton recurrence agrees for 40 cluster, depth, precision and quotient choices."
    )


if __name__ == "__main__":
    check()
