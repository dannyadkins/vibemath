"""Apply the four rank-one tests to the symmetric square of F_29/S_3."""

from itertools import permutations, product

import numpy as np
from flint import nmod_poly
from rank29 import (
    EXPECTED,
    G_POLYNOMIAL,
    P,
    free_differentials,
    free_lifts,
    independent,
    jets,
    signature,
)
from thirteen import Ring


def newton(ring, s, b, c):
    sums = [3 % ring.M, s, ring.sub(ring.mul(s, s), ring.mul(2 % ring.M, b))]
    for _ in range(3, P + 1):
        sums.append(
            ring.add(
                ring.sub(ring.mul(s, sums[-1]), ring.mul(b, sums[-2])),
                ring.mul(c, sums[-3]),
            )
        )
    return sums[-1]


def quadratic_supports():
    field = Ring((1, 1), 2)
    affine = [
        (b, c) for b, c in product(range(4), repeat=2) if newton(field, 1, b, c) == 0
    ]
    assert affine == [(0, 2), (0, 3)]
    assert all(newton(field, 0, u, u) for u in (2, 3))
    base = Ring((1, 1), 4)
    lifts = [
        (b, c)
        for b, c in product(range(16), repeat=2)
        if base.red(b) == 0 and base.red(c) == 2 and newton(base, 1, b, c) == 0
    ]
    assert len(lifts) == 4
    ring = Ring((1, 1, 0, 0), 4)
    omegas = ring.roots([1, 1, 1])
    assert len(omegas) == 2

    def embed(x, omega):
        a, b = base.coeffs(x)
        return ring.add(a, ring.mul(b, omega))

    for b, c in lifts:
        polynomial = [1]
        residues = set()
        for omega in omegas:
            bb, cc = embed(b, omega), embed(c, omega)
            roots = [
                x
                for x in range(ring.size)
                if ring.mul(x, ring.add(ring.mul(x, ring.sub(x, 1)), bb)) == cc
            ]
            assert len(roots) == 3
            for a, b0, c0 in permutations(roots):
                x = ring.mul(ring.neg(a), ring.power(c0, -1))
                y = ring.mul(ring.neg(b0), ring.power(c0, -1))
                t = ring.power(x, P)
                assert ring.add(t, ring.power(y, P)) == 1
                residues.add(ring.red(t))
                new = [0, *polynomial]
                for i, coef in enumerate(polynomial):
                    new[i] = ring.sub(new[i], ring.mul(t, coef))
                polynomial = new
        assert len(residues) == 12 and all(v < 4 for v in polynomial)
        yield tuple(polynomial)


def verify(r, supports):
    shift_g, shift_u, bg, bu, _ = EXPECTED[r]
    ag = signature(r, 1, shift_g, 2, G_POLYNOMIAL)
    c, w, _ = jets(r, 2)
    for tangent in (c, w, [c[0], w[0]]):
        assert independent([ag, *tangent]) and independent([bg, *tangent])
    for _, _, poly in free_lifts(4):
        au = signature(r, 1, shift_u, 3, poly)
        for tangent in (c[0], w[0]):
            assert independent([ag, au, tangent])
    shift = {2: 24, 3: 12, 4: 20, 8: 4}[r]
    for poly in supports:
        digit = signature(r, 1, shift, 4, poly)
        assert digit not in (0, ag)
    # Sum of two integrals in the free disk, including ramified pairs.
    forms = free_differentials(r, 8)
    known = np.array(signature(r, 3, shift_g, 2, G_POLYNOMIAL, 4))
    constant = np.array([2 * ((bu >> i) & 1) for i in range(14)])
    for e, f in product(range(4), repeat=2):
        lin = nmod_poly([0, e, -f], 4)
        counts = lin + lin**2 + 2 * lin**4
        result = constant + 565 * sum(
            int(counts[n]) * forms[n - 1] for n in range(1, 9)
        )
        assert all(np.any((result - i * known) % 4) for i in range(4))
    print(
        "r =",
        r,
        "checked all seven residue disks of the symmetric square",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    supports = list(quadratic_supports())
    for r in (2, 3, 4, 8):
        verify(r, supports)
