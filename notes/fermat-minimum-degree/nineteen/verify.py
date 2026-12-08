"""Replay the finite computations for the exponent-19 lower bound."""

from collections import Counter
from itertools import product

import sympy as sp
from flint import fq_default_ctx

from cusp import analyze
from cusp_mod import check as check_cusp_mod
from finite import MOD, mul, orbit, power, projective, torsion_class
from jets import divisors, rank
from quartic_local import FORM, O, P, equivalent, points
from quartic_log import check_quartic_logs


def check_quartic():
    a, b, c = variables = sp.symbols("a b c")
    f = sum(v * a**i * b**j * c**k for (i, j, k), v in FORM.items())
    for fixed in variables:
        others = [s for s in variables if s != fixed]
        equations = [g.subs(fixed, 1) for g in [f] + [f.diff(s) for s in variables]]
        assert list(sp.groebner(equations, *others, modulus=3)) == [1]
    counts = []
    for n in (1, 2, 3):
        field = fq_default_ctx(3, n)
        elements = [
            sum((v * field.gen() ** i for i, v in enumerate(digits)), field.zero())
            for digits in product(range(3), repeat=n)
        ]
        # On c=0 the two points O and P exhaust the line section.
        count = 2
        for x, y in product(elements, repeat=2):
            val = sum((v * x**i * y**j for (i, j, k), v in FORM.items()), field.zero())
            count += int(val.is_zero())
        counts.append(count)
    assert counts == [4, 10, 28]
    for pt in points(3):
        for u in (0, 3, 6):
            passes = [k for k in (-1, 0, 1) if equivalent(pt, u, k, 3, 28)]
            if pt == O:
                assert passes == ([0] if u == 0 else [])
            elif pt == tuple(x % 3 for x in P):
                assert passes == [{0: 1, 3: -1, 6: 0}[u]]
            else:
                assert passes == []
    check_quartic_logs()
    t = sp.symbols("t")
    cubic = sp.Poly(t**3 + 3 * t**2 - 1, t, modulus=11)
    assert cubic.is_irreducible
    alpha = sp.Poly(10 * t**2 + 5 * t, t, modulus=11)
    assert (alpha * sp.Poly(t**2 * (-1 - t) ** 3, t, modulus=11)) % cubic == sp.Poly(
        1, t, modulus=11
    )
    assert (alpha**70) % cubic == sp.Poly(5 * t**2 + 6, t, modulus=11)
    print("Quartic at 3, rational-point disks, and the degree-57 fiber passed.")


def cycle(pt):
    n, (x, y, z) = pt
    return n, min(orbit(n, projective(n, (y, z, x))))


def cyclic_triple(D):
    # The three distinct cusps or a Frobenius-stable three-cycle.
    cusps = {pt for pt in D if pt[0] == 1}
    if len(cusps) == 3:
        return True
    return any(
        n == 3
        and cycle((n, xyz)) == (n, xyz)
        and projective(n, (xyz[1], xyz[2], xyz[0])) != xyz
        for n, xyz in D
    )


def check_fermat():
    t = sp.symbols("t")
    for n, v in enumerate(MOD[1:], 1):
        assert sp.Poly(
            sum(t**i for i in range(n + 1) if v >> i & 1), t, modulus=2
        ).is_irreducible
        for x in range(1, 1 << n):
            assert mul(n, x, power(n, x, -1)) == 1
    for d, expected in [(3, (12, 3, 0, 0)), (4, (19, 9, 3, 0)), (5, (24, 21, 15, 3))]:
        tally = Counter()
        for D in divisors(d):
            r = rank(D)
            if max(n for n, _ in D) >= 4:
                # Test each class in its own coordinates, with no symmetry reduction.
                assert any(torsion_class(D, flip) is None for flip in (False, True))
                tally["excluded"] += 1
            elif all(n <= 2 for n, _ in D) and r == d:
                tally["unique"] += 1
            elif cyclic_triple(D) and r == d - 1:
                assert all(n <= 3 for n, _ in D)
                tally["cyclic"] += 1
            else:
                assert d == 5 and len(set(D)) == 1 and D[0][0] == 1 and r == 4
                tally["cusp"] += 1
        assert (
            tuple(tally[k] for k in ("unique", "cyclic", "excluded", "cusp"))
            == expected
        )
        print("Degree", d, "residue classes", expected)
    shape = [((0, 1, 2), 5)]
    _, rows = analyze(shape, 8, 4)
    assert rows[2][4] * 19 == 1 and all(v == 0 for j, v in enumerate(rows[2]) if j != 4)
    assert check_cusp_mod(shape) == [1, 2, 4, 0, 0]
    print("Fivefold-cusp power series and finite lift checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the certificate with assertions enabled.")
    check_quartic()
    check_fermat()
