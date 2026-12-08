"""Eliminate the torus variables above four quadratic points on the C19 quotient."""

import sympy as sp

u, v, t = sp.symbols("u v t")
curve = v**2 + u**5 + u**2 * v**5
forms = (
    u**2 * v**2 + u**2 + v**2,
    u**3 + v + u * v**3,
    u * v * (u + v + 1),
)
CASES = [
    ((1, 1, 1), (5, 3, 2), (1559, 1529, 385)),
    ((1, 0, 2), (3, 0, 4), (1483, 1349, 25)),
    ((4, -5, 7), (164, -165, 146), (457, 420, 9)),
]


def check_case(line, image, witness):
    section = sum(k * g for k, g in zip(line, forms))
    equations = [g.subs(v, t - u) for g in (curve, section)]
    subres = sp.subresultants(*equations, u)
    factors = sp.factor_list(sp.Poly(subres[-1], t))[1]
    nontrivial = []
    for f, _ in factors:
        if f.as_expr() not in (t, t + 1):
            nontrivial.append(f)
    assert len(nontrivial) == 1
    f = nontrivial[0]
    assert f.degree() == 6 and f.is_irreducible
    modulus = f.as_expr()

    def reduce_t(z):
        return sp.rem(z, modulus, t)

    # A linear specialized subresultant determines u uniquely for each t.
    for entry in reversed(subres[:-1]):
        reduced = sp.Poly.from_dict(
            {i: reduce_t(c) for i, c in sp.Poly(entry, u).terms()}, (u,)
        )
        if not reduced.is_zero:
            break
    assert reduced.degree() == 1
    U = reduce_t(-reduced.nth(0) * sp.invert(reduced.nth(1), modulus, t))
    V = reduce_t(t - U)

    def at_point(g):
        return reduce_t(g.subs({u: U, v: V}))

    assert U != 0 and V != 0 and at_point(curve) == at_point(section) == 0
    A, B, C = map(at_point, forms)
    i, j, k = image
    assert B != 0 and C != 0 and reduce_t(i * A**2 + j * A * B + k * B**2) == 0
    assert sp.Poly(i * t * t + j * t + k, t).is_irreducible
    q, z, residue = witness
    assert sp.isprime(q) and (q - 1) % 19 == 0
    assert f.eval(z) % q == 0 and f.diff().eval(z) % q != 0
    value = reduce_t(reduce_t(U**2) * reduce_t(V**3)).subs(t, z)
    assert int(value.p) * pow(int(value.q), -1, q) % q == residue
    assert residue and pow(residue, (q - 1) // 19, q) != 1
    # At t=0 the only solution is outside the torus.
    at_zero = sp.Poly(sp.gcd(curve.subs(v, -u), section.subs(v, -u)), u)
    assert at_zero.monic().as_expr() == u ** at_zero.degree()
    print(f"{line}: degree 6 on the quotient torus, degree 114 on the Fermat curve.")


def verify():
    base = sp.gcd(forms[0].subs(v, -1 - u), forms[1].subs(v, -1 - u))
    assert sp.factor(base) == (u**2 + u + 1) ** 2
    for row in CASES:
        check_case(*row)
    # Parameter a/b on the three lines. This also detects the fourth point.
    from quartic_local import FORM

    expected = [{(5, 3, 2)}, {(3, 0, 4)}, {(164, -165, 146), (13, -43, 61)}]
    for (line, _, _), polys in zip(CASES, expected):
        l, m, n = line
        a, b, c = n * t, n, -l * t - m
        cut = sp.Poly(sum(k * a**i * b**j * c**h for (i, j, h), k in FORM.items()), t)
        assert {
            tuple(f.all_coeffs()) for f, _ in cut.factor_list()[1] if f.degree() == 2
        } == polys


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
