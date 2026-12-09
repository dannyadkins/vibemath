"""Frobenius and coordinate-permutation orbits of nonstandard reductions."""

from math import comb

from flint import nmod_poly
from sympy import bernoulli, primerange


def orbits(p):
    t = nmod_poly([0, 1], p)
    section = nmod_poly([0] + [(-1) ** j * (comb(p, j) // p) for j in range(1, p)], p)
    standard = t * (t - 1) * (t**2 - t + 1) ** (1 if p % 6 == 5 else 2)
    residual, remainder = divmod(section, standard)
    assert not remainder and residual.gcd(standard).degree() == 0
    factors = {tuple(map(int, f.coeffs())): e for f, e in residual.factor()[1]}
    result = []
    while factors:
        key = next(iter(factors))
        orbit = {key}
        pending = [key]
        while pending:
            coefficients = pending.pop()
            f = nmod_poly(list(coefficients), p)
            for image in (f(1 - t), nmod_poly(list(reversed(coefficients)), p)):
                monic = image * pow(int(image.leading_coefficient()), -1, p)
                other = tuple(map(int, monic.coeffs()))
                if other not in orbit:
                    orbit.add(other)
                    pending.append(other)
        multiplicities = {factors.pop(other) for other in orbit}
        assert len(multiplicities) == 1
        residue_degree = len(key) - 1
        result.append(
            (len(orbit) * residue_degree, multiplicities.pop(), residue_degree)
        )
    assert sum(size * e for size, e, _ in result) == residual.degree()
    return sorted(result)


def regular(p):
    return all(bernoulli(k).p % p != 0 for k in range(2, p - 2, 2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    exact = {}
    for p in primerange(11, 401):
        if not regular(p):
            continue
        groups = orbits(p)
        if len(groups) == 1 and groups[0][1] == 1:
            exact[p] = groups[0][0]
        if p in (29, 41, 89, 139, 181):
            print(p, "orbit size, multiplicity, residue degree:", groups)
    assert exact == {11: 6, 13: 6, 19: 12, 23: 18, 29: 24, 139: 132, 181: 174}
    print("Exact minima among points with nonstandard reduction:", exact)
