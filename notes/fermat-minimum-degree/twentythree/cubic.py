"""Test all fifteen degree-three residue divisors of F_23 over F_2."""

from quadratic import known_direction, standard_disk_ranks
from sections import JetRing, WEIGHTS, projections
from verify17 import basis


def check():
    W = known_direction()
    ranks = list(standard_disk_ranks(3, W))
    assert len(ranks) == 13 * 2 * 7
    assert {(m, sh, z) for m, sh, z, r in ranks if r < 3} == {
        ((1, 1, 1, 0), sh, 7) for sh in (False, True)
    }
    assert WEIGHTS[:3] == ((1, 3, 19), (2, 6, 15), (3, 9, 11)) and W & 4

    # The different characteristic-zero lift of Q in projections() changes
    # the center. The correction must recover the known rational class in every image.
    r = JetRing(2, 4, 1)
    omega = r.const(2)
    assert projections(r, (omega, r.pow(omega, 2), r.one), 667) == [1399] * 6

    r = JetRing(3, 4, 1)
    for residue in (2, 3):
        for z in range(8):
            dz = r.const(z)
            x = r.add(r.const(residue), dz, dz)
            y = r.pow(r.neg(r.add(r.one, r.pow(x, 23))), pow(23, -1, r.exp))
            rows = projections(r, (x, y, r.one), 2001)
            assert len(basis([1399] + rows)) >= 3, (residue, z, rows)
    print(
        "Exponent 23: all 16 lifts of the two cubic places excluded, known quadratic control passed; the only standard digit surviving is the three-cusp digit handled by the determinant in README.md."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The certificate requires Python assertions.")
    check()
