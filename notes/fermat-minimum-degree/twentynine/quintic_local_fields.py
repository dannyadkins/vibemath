"""Check the exponent-29 quintic at 5, 7 and 13 using exact arithmetic."""

from itertools import product

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_mat, nmod_poly


def subset_degrees(degrees):
    sums = {0}
    for degree in degrees:
        sums |= {s + degree for s in sums}
    return sums


def optimal_coordinate(rational, sextics):
    # In the chart 2X+3Y+Z=1 write T=X, U=Y. Test the function
    # U+2(T^2+TU+U^2) and its differential on the Fermat curve.
    residues = []
    for x, y, z in rational:
        scale = pow((2*x+3*y+z) % 7, -1, 7)
        t, u, v = (a*scale % 7 for a in (x, y, z))
        residues.append((u + 2*(t*t+t*u+u*u)) % 7)
        dx, dy = 29*(u**28-3*v**28), -29*(t**28-2*v**28)
        assert ((4*t+2*u)*dx + (1+2*t+4*u)*dy) % 7
    assert residues == [1, 2, 3, 0, 2, 4, 6, 5]
    seen = set()
    x = nmod_poly([0, 1], 7)
    for f in sextics:
        def inverse(a):
            gcd, s, _ = a.xgcd(f)
            assert gcd.is_one()
            return s
        y = x*inverse(x-1) % f
        scale = inverse(2*x+3*y-1)
        t, u = x*scale % f, y*scale % f
        theta = (u + 2*(t*t+t*u+u*u)) % f
        rows = [(theta*x**j % f).coeffs() for j in range(6)]
        entries = [int(row[k]) if k < len(row) else 0 for row in rows for k in range(6)]
        charpoly = nmod_mat(6, 6, entries, 7).charpoly()
        assert charpoly.factor()[1] == [(charpoly, 1)]
        seen.add(tuple(map(int, charpoly.coeffs())))
    assert len(seen) == 8


def rational_centers():
    q = 7
    cusps = [(0, 1, -1), (1, 0, -1), (1, -1, 0)]
    centers = [(x, y, -1) for x, y in product(range(1, q), repeat=2)
               if (x**29 + y**29 - 1) % q == 0]
    assert len(centers) == 5
    for x, y, z in cusps + centers:
        assert (2*x + 3*y + z) % q
    digits = []
    for x, y, z in centers:
        lifts = [y + q*j for j in range(q) if (x**29 + (y+q*j)**29 - 1) % q**2 == 0]
        assert len(lifts) == 1
        v, = lifts
        g = (x*v + x*z + v*z)*(x+v)*(x+z)*(v+z) + 14*(2*x+3*v+z)**5
        assert g % q == 0 and g % q**2
        digits.append(g // q % q)
    t = nmod_poly([0, 1], q)
    conic = (t-1)**29*(t**29-1) + t**29
    factors = conic.factor()[1]
    assert sorted((f.degree(), mult) for f, mult in factors) == [(1, 2)]*5 + [(6, 1)]*8
    optimal_coordinate(cusps + centers, [f for f, mult in factors if mult == 1])
    print("Five torus digits on the Fermat lift:", digits)
    indices = [(29, 1)]*3 + [(2, 1)]*5 + [(1, 6)]*8
    assert sum(e*f for e, f in indices) == 145 and sum((e-1)*f for e, f in indices) == 89
    return [e*f for e, f in indices]


def section_resultant():
    ring = fmpz_mpoly_ctx.get(("x", "y"))
    x, y = ring.gens()
    f = x**29 + y**29 - 1
    g = (x*y-x-y)*(x+y)*(x-1)*(y-1) + 14*(2*x+3*y-1)**5
    resultant = f.resultant(g, 1)
    assert resultant.degrees() == (145, 0)
    return fmpz_poly([resultant[i, 0] for i in range(146)])


def verify():
    possible = subset_degrees(rational_centers())
    poly = section_resultant()
    for q, expected in [(5, [19, 23, 103]), (13, [2, 2, 9, 13, 119])]:
        reduced = nmod_poly(poly.coeffs(), q)
        assert reduced.degree() == 145 and reduced.gcd(reduced.derivative()).degree() == 0
        factors = reduced.factor()[1]
        degrees = sorted(f.degree() for f, multiplicity in factors if multiplicity == 1)
        assert degrees == expected
        possible &= subset_degrees(degrees)
        if q == 5:
            assert all(d == 0 or d > 27 for d in possible)
        print("q =", q, "factor degrees", degrees, "surviving subset sums", sorted(possible))
    assert possible == {0, 145}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
