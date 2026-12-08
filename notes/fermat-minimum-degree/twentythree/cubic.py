"""Test all fifteen degree-three residue divisors of F_23 over F_2."""

from quadratic import known_direction, standard_disk_ranks
from sections import JetRing, WEIGHTS, canonical_offset, derivative, evaluate, field
from local17 import PERMS
from verify17 import basis


def projections(r, xyz, order):
    """Compute all six graded Abel images directly for a divisor lift modulo four."""
    n = r.n
    ff = field(n)
    rows = []
    for i, j, k in PERMS:
        den = r.pow(xyz[k], r.exp - 1)
        x, y = (r.mul(xyz[a], den) for a in (i, j))
        t = r.neg(r.pow(x, 23))
        a = r.at(t, 0)
        orbit = {ff.power(a, 1 << b) for b in range(n)}
        assert len(orbit) == n
        first = min(orbit)
        if n == 2:
            Q = (1, 1, 1)
        elif first == 2:
            Q = (1, 1, 0, 1)
        else:
            assert first == 3
            Q = (1, 0, 1, 1)
        offset = canonical_offset(first, Q, order, 1)
        displacement = evaluate(r, Q, t)
        assert all(int(v[0]) % 2 == 0 for v in displacement)
        digit = sum((int(v[0]) // 2) << b for b, v in enumerate(displacement))
        jac = r.at(evaluate(r, derivative(Q), t), 0)
        assert jac
        digit = ff.product(digit, ff.power(jac, -1))
        for col, (u, v, _) in enumerate(WEIGHTS):
            form = ff.product(
                ff.power(r.at(x, 0), u - 23), ff.power(r.at(y, 0), v - 23)
            )
            offset ^= ff.traces[ff.product(digit, form)] << col
        rows.append(offset)
    return rows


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
