"""Compute good-prime local factors and maximal-order discriminants from critical values."""

import argparse
import ast
import subprocess
from collections import Counter
from math import gcd

from flint import fmpz, fmpz_mod_poly_ctx, fmpz_poly

X = fmpz_poly([0, 1])


def residual(p):
    b = 1 if p % 6 == 5 else 2
    section, rem = divmod(
        (1 - X) ** p + X**p - 1, p * X * (X - 1) * (X**2 - X + 1) ** b
    )
    assert rem == 0 and section.leading_coefficient() == 1
    return section


def critical_digit(n, p, q, phi):
    """Lift one root of unity in Z_q[t]/(phi); return the contact depth and unit."""
    f0 = fmpz_mod_poly_ctx(q)
    coeffs = [int(c) for c in phi.coeffs()]
    precision = 2
    while True:
        modulus = q**precision
        ring = fmpz_mod_poly_ctx(modulus)
        f = ring(coeffs)
        z = ring.gen() % f
        known = 1
        while known < precision:
            error = pow(z, n, f) - 1
            z = (z * (1 - error * pow(n, -1, modulus))) % f
            known *= 2
        assert pow(z, n, f) == 1
        delta = pow(z + 1, n, f) - 1
        if delta:
            content = gcd(modulus, *map(int, delta.coeffs()))
            depth = 0
            while content % q == 0:
                content //= q
                depth += 1
            unit = f0([int(c) // q**depth for c in delta.coeffs()])
            # Square class of -2 P(a)/P''(a), with its uniformizer power removed.
            den = n * (1 if p == q else p)
            unit = (2 * f0.gen() * unit * pow(den, -1, q)) % phi
            return depth - int(p == q), unit
        precision *= 2


def critical_disks(p, q):
    """Yield the residue polynomial, normalized depth and type at each double root."""
    ring = fmpz_mod_poly_ctx(q)
    x = ring.gen()
    n = p - 1
    # Use critical ratio z=x/(1-x). Exclude exact standard contacts.
    roots = x**n - 1
    candidates = (pow(x + 1, n, roots) - 1).gcd(roots)
    candidates //= candidates.gcd(x * x + x + 1)
    for phi, multiplicity in candidates.factor()[1]:
        assert multiplicity == 1
        a, unit = critical_digit(n, p, q, phi)
        if a == 0:
            continue
        assert a > 0
        b = phi.degree()
        if a % 2:
            kind = "ramified"
        else:
            kind = "split" if pow(unit, (q**b - 1) // 2, phi) == 1 else "inert"
        yield phi, a, kind


def local_profile(p, q):
    if (
        p < 11
        or not fmpz(p).is_prime()
        or q < 5
        or not fmpz(q).is_prime()
        or (p - 1) % q == 0
    ):
        raise ValueError("Expected p prime >= 11, q prime >= 5, q not dividing p-1.")
    ring = fmpz_mod_poly_ctx(q)
    f = ring(residual(p).coeffs())
    simple_degrees = []
    double_degrees = []
    for h, e in f.factor()[1]:
        assert e in (1, 2)
        (simple_degrees if e == 1 else double_degrees).append(h.degree())
    disks = [(phi.degree(), a, kind) for phi, a, kind in critical_disks(p, q)]
    local = list(simple_degrees)
    for b, _, kind in disks:
        local.extend([b, b] if kind == "split" else [2 * b])
    assert sorted(double_degrees) == sorted(b for b, _, _ in disks)
    assert sum(local) == f.degree()
    poly_disc = sum(b * a for b, a, _ in disks)
    field_disc = sum(b for b, a, _ in disks if a % 2)
    index = sum(b * (a // 2) for b, a, _ in disks)
    assert poly_disc == field_disc + 2 * index
    return sorted(local), disks, poly_disc, field_disc, index


def check_pari(gp, pairs):
    """Independently compute p-adic factors and local maximal-order discriminants."""
    prelude = """
check(p,q) = {
  my(P=(x^p+(1-x)^p-1)/(p*x*(x-1)*(x^2-x+1)^if(p%6==5,1,2)));
  my(fs=factorpadic(P,q,3), df=0);
  my(ff=factor(P)); for(i=1,matsize(ff)[1], df+=valuation(nfdisc([ff[i,1],[q]]),q));
  print([p,q,vecsort(vector(matsize(fs)[1],i,poldegree(fs[i,1]))),valuation(poldisc(P),q),df]);
}
"""
    data = prelude + "".join(f"check({p},{q})\n" for p, q in pairs)
    result = subprocess.run(
        [gp, "-fq", "-s", "300M"],
        input=data,
        capture_output=True,
        text=True,
        check=True,
    )
    assert not result.stderr, result.stderr
    rows = [ast.literal_eval(line) for line in result.stdout.splitlines()]
    assert [(row[0], row[1]) for row in rows] == pairs
    for p, q, degrees, poly, field in rows:
        want, _, den, num, _ = local_profile(p, q)
        assert (degrees, poly) == (want, den)
        assert num == field


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--gp", help="PARI/GP executable for the independent verification"
    )
    args = parser.parse_args()
    pairs = []
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        f = residual(p)
        disc = abs(f.resultant(f.derivative()))
        for q, _ in disc.factor():
            if q >= 5 and (p - 1) % q:
                pairs.append((p, int(q)))
    pairs.extend([(59, 59), (157, 79), (233, 59)])
    modes = Counter()
    for p, q in pairs:
        _, disks, poly, field, index = local_profile(p, q)
        modes.update(kind for _, _, kind in disks)
        if p in (59, 157, 233):
            print(
                p,
                q,
                dict(Counter(disks)),
                "discriminants and index",
                poly,
                field,
                index,
                flush=True,
            )
    assert all(modes[k] for k in ("ramified", "split", "inert"))
    print("Checked", len(pairs), "prime pairs;", dict(modes), flush=True)
    if args.gp:
        check_pari(args.gp, pairs)
        print("PARI factor degrees and maximal-order checks passed.", flush=True)
