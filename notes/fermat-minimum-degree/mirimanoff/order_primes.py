"""Local degrees and order index on the Fermat line at primes dividing 6(p-1)."""

import argparse
import ast
import subprocess

from critical_index import critical_digit, residual
from flint import fmpz, fmpz_mod_poly_ctx


def dyadic_pair(p, a, m, phi):
    """Resolve the inner quadratic at a nonstandard binary critical center."""
    degree = phi.degree()
    precision = a + 4
    modulus = 2**precision
    ring = fmpz_mod_poly_ctx(modulus)
    residue = fmpz_mod_poly_ctx(2)
    lift_phi = ring([int(c) for c in phi.coeffs()])
    z = ring.gen() % lift_phi
    known = 1
    while known < precision:
        z = z * (1 - (pow(z, m, lift_phi) - 1) * pow(m, -1, modulus)) % lift_phi
        known *= 2
    assert pow(z, m, lift_phi) == 1
    unit_exponent = (2**degree - 1) * modulus
    c = z * pow(1 + z, unit_exponent - 1, lift_phi) % lift_phi

    def section(x):
        return (pow(x, p, lift_phi) + pow(1 - x, p, lift_phi) - 1) * pow(p, -1, modulus)

    def digit(value, shift):
        assert all(int(t) % 2**shift == 0 for t in value.coeffs())
        return residue([int(t) >> shift for t in value.coeffs()])

    constant = digit(section(c), a + 1)
    quadratic = constant + digit(section(c + 2), a + 1)
    assert constant and quadratic
    u = pow(constant * quadratic.inverse_mod(phi), 2 ** (degree - 1), phi)
    center = c + 2 * ring([int(t) for t in u.coeffs()])
    value = section(center)
    if digit(value, a + 2):
        return [(2, degree)], degree
    constant = digit(value, a + 3)
    derivative = pow(center, p - 1, lift_phi) - pow(1 - center, p - 1, lift_phi)
    linear = digit(derivative, a + 1)
    term = constant * quadratic * pow(linear.inverse_mod(phi), 2, phi) % phi
    trace = residue.zero()
    for _ in range(degree):
        trace += term
        term = pow(term, 2, phi)
    assert trace == 0 or trace == 1
    places = [(1, degree), (1, degree)] if trace == 0 else [(1, 2 * degree)]
    return places, 2 * degree


def local_layers(p, q):
    if p < 11 or not fmpz(p).is_prime() or not fmpz(q).is_prime():
        raise ValueError("Expected primes p >= 11 and q in the support of 6(p-1).")
    m, a = p - 1, 0
    while m % q == 0:
        m //= q
        a += 1
    if a == 0 and q != 3:
        raise ValueError("At other primes use critical_index.local_profile.")
    ring = fmpz_mod_poly_ctx(q)
    x = ring.gen()
    f = ring(residual(p).coeffs())
    places = [(1, h.degree()) for h, e in f.factor()[1] if e == 1]
    roots = x**m - 1
    candidates = roots.gcd(pow(x + 1, m, roots) - 1)
    index = 0
    for phi, _ in candidates.factor()[1]:
        b = phi.degree()
        lengths = [2] + [q**j + int(j % b == 0) for j in range(1, a + 1)]
        standard = not ((x * x + x + 1) % phi)
        if q == 2:
            assert b >= 2
            first, removed = 2, 2 if standard else 0
            if not standard:
                inner, delta = dyadic_pair(p, a, m, phi)
                places.extend(inner)
                index += delta
        elif q == 3 and b == 1:
            assert standard
            if a == 0:
                continue
            # The entire first four roots are the twice-counted standard pair.
            first, removed = 2, 4
        elif q == 3 and a:
            # Polygon from (0,a+1) to (3,a-1): a single cubic of slope -2/3.
            places.append((3, b))
            index += b
            first, removed = 2, 0
        else:
            first, removed = 1, 2 if standard else 0
            if not standard:
                depth, unit = critical_digit(m, p, q, phi)
                assert depth > 0
                index += b * (depth // 2)
                if depth % 2:
                    places.append((2, b))
                elif pow(unit, (q**b - 1) // 2, phi) == 1:
                    places.extend([(1, b), (1, b)])
                else:
                    places.append((1, 2 * b))
        for j in range(first, a + 1):
            places.append((lengths[j] - lengths[j - 1], b))
            index += b * (lengths[j - 1] - removed)
    assert sum(e * b for e, b in places) == f.degree(), (p, q, places)
    return sorted(places), index


def pari_checks(gp, cases):
    source = """
check(p,q) = {
  my(P=(x^p+(1-x)^p-1)/(p*x*(x-1)*(x^2-x+1)^if(p%6==5,1,2)), fs=factor(P), v=0, places=List(), degrees);
  for(i=1,matsize(fs)[1],
    my(F=fs[i,1]);
    if(p<=43, my(K=nfinit([F,[q]],4)); v+=valuation(K.disc,q);
      foreach(idealprimedec(K,q), pr, listput(places,[pr.e,pr.f])),
      v+=valuation(nfdisc([F,[q]]),q))
  );
  fs=factorpadic(P,q,4); degrees=vecsort(vector(matsize(fs)[1],i,poldegree(fs[i,1])));
  print([p,q,degrees,vecsort(Vec(places)),(valuation(poldisc(P),q)-v)/2]);
}
"""
    data = source + "".join(f"check({p},{q})\n" for p, q in cases)
    result = subprocess.run(
        [gp, "-fq", "-s", "500M"],
        input=data,
        text=True,
        capture_output=True,
        check=True,
    )
    assert not result.stderr, result.stderr
    rows = [ast.literal_eval(line) for line in result.stdout.splitlines()]
    assert [(row[0], row[1]) for row in rows] == list(cases)
    for p, q, degrees, places, index in rows:
        want, want_index = cases[p, q]
        assert degrees == sorted(e * f for e, f in want), (p, q, degrees, want)
        assert index == want_index, (p, q, index, want_index)
        if p <= 43:
            assert list(map(tuple, places)) == want, (p, q, places, want)


def check_271():
    """Use the local factor degrees at 2, 3 and 5 to exclude every rational cut."""
    section = residual(271)
    residues = exact = {d for d in range(6, section.degree() // 2 + 1, 6)}

    def sums(degrees):
        possible = {0}
        for d in degrees:
            possible |= {v + d for v in possible}
        return possible

    for q in (2, 3, 5):
        factors = fmpz_mod_poly_ctx(q)(section.coeffs()).factor()[1]
        residues = residues & sums(h.degree() for h, r in factors for _ in range(r))
        places, _ = local_layers(271, q)
        exact = exact & sums(e * f for e, f in places)
        if q == 3:
            assert exact == {24}
    assert residues == {12} and not exact


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--gp", help="PARI/GP executable for independent maximal-order checks"
    )
    args = parser.parse_args()
    check_271()
    cases = {}
    for p in range(11, 160, 2):
        if fmpz(p).is_prime():
            for q in {3} | {int(ell) for ell, _ in fmpz(p - 1).factor()}:
                cases[p, q] = local_layers(p, q)
    for p, q in ((241, 5), (433, 3)):
        cases[p, q] = local_layers(p, q)
    for p, q in ((29, 2), (73, 2), (73, 3), (101, 5), (151, 5), (241, 5), (433, 3)):
        places, index = cases[p, q]
        print(
            p,
            q,
            "ramified places",
            [(e, f) for e, f in places if e > 1],
            "index exponent",
            index,
            flush=True,
        )
    print("Computed", len(cases), "local profiles.", flush=True)
    if args.gp:
        pari_checks(args.gp, cases)
        print(
            "PARI verifies all factor degrees and order indices, and all (e,f) through p=43.",
            flush=True,
        )
