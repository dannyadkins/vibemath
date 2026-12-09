"""Explicit-formula upper bounds for four Jacobi-sum L-functions, conditional on GRH."""

from flint import arb, ctx, fmpz, fmpz_poly, fq_default_ctx

BOUND = 2**16
INDICES = (2, 3, 4, 8)


def prime_generator(q):
    divisors = [int(t) for t, _ in fmpz(q - 1).factor()]
    return next(
        g for g in range(2, q) if all(pow(g, (q - 1) // t, q) != 1 for t in divisors)
    )


def split_counts(q):
    gen = prime_generator(q)
    logs = bytearray(q)
    t = 1
    for i in range(q - 1):
        logs[t] = i % 29
        t = t * gen % q
    assert t == 1
    for r in INDICES:
        bins = [0] * 29
        for a in range(2, q):
            bins[(logs[a] + r * logs[q + 1 - a]) % 29] += 1
        yield r, bins


def quadratic_counts(q):
    field = fq_default_ctx(q, 2)
    points = [field(i) + field(j) * field.gen() for j in range(q) for i in range(q)]
    power = (q * q - 1) // 29
    # Frobenius over F_(q^2) fixes all 29th roots of unity.
    for r in INDICES:
        n = sum(
            1 for t in points if t != 0 and t != 1 and (t * (1 - t) ** r) ** power == 1
        )
        yield r, q * q - 2 - 29 * n


def check():
    ctx.prec = 96
    R = arb(2).log() * 16
    sums = {r: arb(0) for r in INDICES}
    cyclotomic_relation = fmpz_poly([-1] + [0] * 28 + [1])
    used = []

    def add(q, n, r, trace):
        sums[r] += (1 - arb(n).log() / R) * arb(q).log() * trace / n

    for q in range(2, BOUND + 1):
        if q == 29 or not fmpz(q).is_prime():
            continue
        if q % 29 == 1:
            for r, bins in split_counts(q):
                jacobi = -fmpz_poly(bins)
                frob = fmpz_poly([1])
                n = q
                while n <= BOUND:
                    frob = frob * jacobi % cyclotomic_relation
                    trace = int(29 * frob[0] - sum(frob.coeffs()))
                    if n == q:
                        assert trace == q - 2 - 29 * bins[0]
                    assert trace * trace <= 28**2 * n
                    add(q, n, r, trace)
                    n *= q
        else:
            n = q
            residue = q % 29
            while n <= BOUND:
                if residue == 1:
                    used.append((q, n))
                n *= q
                residue = residue * q % 29
    assert used == [(173, 173**2)]
    for r, trace in quadratic_counts(173):
        assert trace == -28 * 173
        add(173, 173**2, r, trace)
    # Shu's conductor criterion uses the Fermat quotient of this rational unit.
    for r, expected in ((2, 15), (3, 8), (4, 6), (8, 15)):
        t = 28 - r
        unit = pow(r, r, 29**2) * pow(t - 29, t, 29**2)
        assert pow(unit, 28, 29**2) == 1 + 29 * expected
    for r, bins in split_counts(59):
        # Conjugates of j + conjugate(j) agree exactly when the coefficient
        # vectors differ by a multiple of the all-ones cyclotomic relation.
        coeffs = [-bins[i] - bins[-i] for i in range(29)]
        traces = {
            tuple(coeffs[a * j % 29] - coeffs[0] for j in range(1, 29))
            for a in range(1, 29)
        }
        assert len(traces) == 14, r
    common = (
        29 * arb(29).log()
        - 28 * ((2 * arb.pi()).log() + arb.const_euler())
        + 28 * arb.pi() ** 2 / (6 * R)
    )
    for r in INDICES:
        bound = (common - 2 * sums[r]) / R
        assert bound < (4 if r == 2 else 3)
        print(f"r={r}: conditional upper bound for the analytic order {bound}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
