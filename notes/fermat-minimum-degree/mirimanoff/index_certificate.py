"""Compute the full Fermat line order index from cyclotomic integers and local layers."""

import argparse
import ast
import subprocess
from functools import cache
from itertools import permutations
from math import gcd, prod

from check_factor_degrees import certify, invariant_coefficients
from critical_index import X, local_profile, residual
from flint import fmpq_poly, fmpz, fmpz_mat, fmpz_poly, nmod_poly
from order_primes import local_layers


def order_representatives(m):
    """Trinomial values up to conjugation and multiplication by roots of unity."""
    units = [a for a in range(m) if gcd(a, m) == 1]
    seen = set()
    for i in range(m):
        for j in range(m):
            if (i, j) in seen or gcd(i, j, m) != 1:
                continue
            if m % 2:
                changes = [(i, j), (-i, j - i)]
            else:
                terms = (0, i, (j + m // 2) % m)
                changes = [(b - a, c - a + m // 2) for a, b, c in permutations(terms)]
            for v, w in changes:
                if gcd(v, w, m) == 1:
                    seen.update((a * v % m, a * w % m) for a in units)
            yield i, j


@cache
def contacts(m):
    """All q outside 6m with some finite contact depth at least two."""
    phi = fmpz_poly.cyclotomic(m)
    modulus = fmpq_poly(phi)
    result = {}
    for i, j in order_representatives(m):
        value = (1 + X**i - X**j) % phi
        if not value:
            continue
        g, inverse, _ = fmpq_poly(value).xgcd(modulus)
        assert g == 1
        denominator = inverse.denom()
        assert (value * inverse.numer()) % phi == fmpz_poly([denominator]) % phi
        # FLINT stores rational polynomials with a common reduced denominator.
        assert gcd(int(denominator), int(inverse.numer().content())) == 1
        factors = denominator.factor()
        assert prod(q**a for q, a in factors) == denominator
        for prime, depth in factors:
            assert prime.is_prime()
            q = int(prime)
            if depth >= 2 and (6 * m) % q:
                result[q] = max(result.get(q, 0), depth)
    return result


def index_factors(p):
    n = p - 1
    candidates = {
        q
        for m in range(1, n + 1)
        if n % m == 0
        for q, depth in contacts(m).items()
        if (6 * n) % q and depth >= 2 + int(q == p)
    }
    good = {q: local_profile(p, q)[-1] for q in sorted(candidates)}
    assert all(good.values())
    bad = {}
    for prime, _ in fmpz(6 * n).factor():
        q = int(prime)
        exponent = local_layers(p, q)[1]
        if exponent:
            bad[q] = exponent
    return good, bad


def multiplication_smith(h, value):
    """Smith entries of multiplication by value in the integral power basis."""
    assert h.leading_coefficient() == 1
    value %= h
    degree = h.degree()
    columns = []
    for _ in range(degree):
        columns.append([value[j] for j in range(degree)])
        value = (X * value) % h
    matrix = fmpz_mat(columns)
    smith = matrix.snf()
    entries = [abs(smith[j, j]) for j in range(degree)]
    assert all(entries) and abs(matrix.det()) == prod(entries)
    return entries


def smith_entries(p):
    n = p - 1
    h = (X**n - 1) // (X + 1)
    if n % 3 == 0:
        h //= X**2 + X + 1
    value = ((1 + X) ** n - 1) % h
    assert all(c % p == 0 for c in value.coeffs())
    return multiplication_smith(h, value // p)


def graph_exception_integer(g, p):
    """Return a nonzero resultant containing the nonordinary primes away from p."""
    n = p - 1
    f = X**p + g**p - 1
    u = X**n + g**n * g.derivative()
    j = (
        n * g.derivative() * (X * g.derivative() - g)
        + X * g * g.derivative().derivative()
    )
    assert f.derivative() == p * u and f.gcd(u) == 1
    assert X * g * u.derivative() - n * g * u == g**n * j
    for t in range(j.degree() + 1):
        exception_integer = j.resultant(f + t * u)
        if exception_integer:
            return t, abs(exception_integer)
    raise ArithmeticError("No resultant avoided the roots of the curvature polynomial.")


def check_ordinary_sections():
    """Test ordinary and nonordinary disks on five Fermat conic sections."""
    for b, c, q, ordinary, depths in [
        (3, 5, 7, True, [1, 1]),
        (31, 40, 7, True, [2, 2]),
        (80, 285, 7, True, [3, 3]),
        (0, 0, 5, True, [1] * 11),
        (80, 13, 13, False, [2, 2]),
    ]:
        g = X**2 + b * X + c
        f = X**11 + g**11 - 1
        _, exception_integer = graph_exception_integer(g, 11)
        if not ordinary:
            assert exception_integer % q == 0
        residue = nmod_poly([int(a) % q for a in f.coeffs()], q)
        df = residue.derivative()
        assert (residue.gcd(df).gcd(df.derivative()) == 1) == ordinary
        valuations = []
        for entry in multiplication_smith(f, f.derivative()):
            a = 0
            while entry % q == 0:
                entry //= q
                a += 1
            if a:
                valuations.append(a)
        assert valuations == depths
    # The section has a simple root at x=1 that is also a root of J.
    # Using the unshifted resultant would incorrectly return zero.
    assert graph_exception_integer((X - 1) ** 2, 11)[0] > 0


def check_small(p, good):
    """Compare the full Smith table, exact Wendt identity, and good index."""
    n = p - 1
    entries = smith_entries(p)
    index = {}
    for entry in entries:
        for q, a in entry.factor():
            q = int(q)
            if (6 * n) % q and a >= 2:
                index[q] = index.get(q, 0) + a // 2
    assert good == index
    f = residual(p)
    disc = abs(f.resultant(f.derivative()))
    h = X**n - 1
    if n % 3 == 0:
        h //= X**2 + X + 1
    wendt = abs(h.resultant((1 + X) ** n - 1))
    if n % 3:
        assert 3 * p ** (n - 1) * disc == wendt
    else:
        wendt *= n**2
        assert n**8 * p ** (n - 3) * disc == 324 * wendt
    assert prod(entries) == wendt // (n ** (2 * int(n % 3 == 0)) * p ** len(entries))


def check_pari(gp, indices, local_checks):
    source = """
index(p) = {
  my(P=(x^p+(1-x)^p-1)/(p*x*(x-1)*(x^2-x+1)^if(p%6==5,1,2)));
  my(fs=factor(P), disc=prod(i=1,matsize(fs)[1],abs(nfdisc(fs[i,1]))));
  my(n=abs(poldisc(P))/disc); if(!issquare(n), error("non-square index"));
  print([p,sqrtint(n)]);
}
localindex(p,q) = {
  my(P=(x^p+(1-x)^p-1)/(p*x*(x-1)*(x^2-x+1)^if(p%6==5,1,2)));
  my(fs=factor(P), df=sum(i=1,matsize(fs)[1],valuation(nfdisc([fs[i,1],[q]]),q)));
  print([p,q,valuation(poldisc(P),q)-df]);
}
"""
    source += """
graphdisc(b,c,q) = {
  my(P=x^11+(x^2+b*x+c)^11-1, fs=factor(P));
  print([b,c,q,sum(i=1,matsize(fs)[1],valuation(nfdisc([fs[i,1],[q]]),q))]);
}
"""
    graphs = {
        (3, 5, 7): 2,
        (31, 40, 7): 0,
        (80, 285, 7): 2,
        (0, 0, 5): 11,
        (80, 13, 13): 2,
    }
    data = source + "".join(f"index({p})\n" for p in indices)
    data += "".join(f"localindex({p},{q})\n" for p, q in local_checks)
    data += "".join(f"graphdisc({b},{c},{q})\n" for b, c, q in graphs)
    report = subprocess.run(
        [gp, "-fq", "-s", "500M"],
        input=data,
        text=True,
        capture_output=True,
        check=True,
    )
    assert not report.stderr, report.stderr
    rows = [ast.literal_eval(line) for line in report.stdout.splitlines()]
    assert dict(row for row in rows if len(row) == 2) == indices
    assert {tuple(row[:3]): row[3] for row in rows if len(row) == 4} == graphs
    assert {(p, q): delta for p, q, delta in (r for r in rows if len(r) == 3)} == {
        pair: 2 * exponent for pair, exponent in local_checks.items()
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=401)
    parser.add_argument("--extra", nargs="*", type=int, default=[])
    parser.add_argument(
        "--gp", help="PARI/GP executable for independent field-discriminant checks"
    )
    args = parser.parse_args()
    primes = {p for p in range(11, args.bound + 1, 2) if fmpz(p).is_prime()}
    for p in args.extra:
        if p < 11 or not fmpz(p).is_prime():
            parser.error(f"not a prime exponent >= 11: {p}")
        primes.add(p)
    check_ordinary_sections()
    exceptional, maximal, small = {}, [], {}
    for p in sorted(primes):
        good, bad = index_factors(p)
        index = prod(q**a for q, a in (good | bad).items())
        if good and p <= 401:
            exceptional[p] = good
        if index == 1 and p <= 401:
            maximal.append(p)
        if p <= 61:
            check_small(p, good)
        if p <= 43:
            small[p] = index
        if p in args.extra:
            print(p, "index prime exponents", good | bad, flush=True)
            if p in (1009, 1051):
                # log I < bit_length(I)*log(2) < 7*bit_length(I)/10.
                degree = 6
                if p == 1009:
                    assert good | bad == {2: 924, 3: 24, 7: 90, 17: 6, 71: 6, 337: 6}
                    # No factor of degree 1, 2, or 3 in T mod 101.
                    t = nmod_poly([c % 101 for c in invariant_coefficients(p)], 101)
                    x = nmod_poly([0, 1], 101)
                    for j in range(1, 4):
                        assert t.gcd(x.pow_mod(101**j, t) - x) == 1
                    degree = 24
                else:
                    assert good | bad == {2: 36, 5: 6, 7: 6, 701: 6}
                assert 24 * 7 * index.bit_length() < 10 * p * degree
                certify(p, (11, 101) if p == 1009 else (59,))
    if args.bound >= 401:
        assert exceptional == {
            61: {11: 6},
            157: {79: 6},
            181: {11: 6},
            233: {59: 12},
            241: {11: 6},
            313: {79: 6},
            347: {1039: 6},
            349: {59: 12},
            367: {13: 6},
            379: {757: 6},
        }
        assert len(maximal) == 38
    print("Good-prime index exceptions through", min(401, args.bound), exceptional)
    print("Maximal polynomial orders through", min(401, args.bound), maximal)
    if args.gp:
        local_checks = {
            (p, q): exceptional[p][q]
            for p, q in [(61, 11), (157, 79)]
            if p in exceptional
        }
        check_pari(args.gp, small, local_checks)
        print("Independent PARI field discriminants and full indices agree.")


if __name__ == "__main__":
    main()
