"""Exact finite checks for the rotated-pole bound and the continued cusp rows."""

from math import comb
from random import Random

from flint import nmod_poly as N


def moments(p):
    w = N([0, 1], p)
    f = w * w - w + 1
    wb = 1 - w
    delta = w - wb
    h = p // 3
    negative = 0
    checks = 0
    # Lagrange weights for evaluating a degree below p-2 polynomial
    # at 1 in the Z chart from all allowed roots of unity.
    targets = [w**0, -wb, -w]
    knots = []
    for u in range(2, p):
        Z = (u - wb) * (u - w).pow_mod(p * p - 2, f) % f
        knots.append(Z)
    weights = []
    for t in targets:
        # Q=(Z^(p+1)-1)/(Z^3-1). Q(t)=1/3 and Q'(Z)=1/(Z*(Z^3-1)).
        weights.append(
            [z * (z**3 - 1) * (3 * (t - z)).pow_mod(p * p - 2, f) % f for z in knots]
        )
    assert all(sum(row) % f == 1 for row in weights)
    rows = []
    for u in range(2, p):
        points = []
        for q in range(2, p):
            a = u * q % p
            if a < q:
                points.append(
                    (q, comb(q, a) * w.pow_mod(a, f) * wb.pow_mod(q - a, f) % f)
                )
        rows.append(points)
    for e in range(-h, h + 1):
        values = []
        for row, z in zip(rows, knots, strict=True):
            B = sum(pow(q, e, p) * c for q, c in row) % f
            values.append(
                B
                * (z - 1).pow_mod(p * p - 2, f)
                * (1 - z).pow_mod((-e) % (p * p - 1), f)
                % f
            )
        D = -w * sum(pow(k, e, p) * wb.pow_mod(k, f) for k in range(1, p)) % f
        for t, wt in zip(targets, weights, strict=True):
            v = sum(c * a for c, a in zip(values, wt, strict=True)) % f
            assert (
                v * delta * (-delta).pow_mod(e % (p * p - 1), f)
                - D * t.pow_mod(e % 3, f)
            ) % f == 0, (p, e, t)
            checks += 1
            negative += int(e < 0)
    return checks, negative


def principal_parts(p):
    rng = Random(p)
    v = N([0, 1], p)
    f = v * v - v + 1
    # Evaluate the normalized columns on the three formal branches at w.
    # Use the Laurent principal parts through order -1. Each theta derivative
    # multiplies the old coefficient by the negative pole order.
    r = -v
    assert (r**2 + r + 1) % f == 0
    count = 0
    for d in range(1, p // 3 + 1):
        for mode in (1, 2):
            missing = rng.randrange(3)
            top = d
            terms = {}
            for i in range(top):
                if (mode == 1 and i % 3 != missing) or (mode == 2 and i % 3 == missing):
                    continue
                coeff = rng.randrange(1, p)
                for j in range(1, i + 1):
                    coeff = -j * coeff % p
                terms[i + 1] = coeff
            for k, a in terms.items():
                idx = (-(k - 1) - 1) % 3
                if mode == 1:
                    assert (
                        a * (r.pow_mod(idx, f) - r.pow_mod((-missing - 1) % 3, f)) % f
                        == 0
                    )
                else:
                    assert (
                        sum(
                            a * r.pow_mod(((idx + missing + 1) * j) % 3, f)
                            for j in range(3)
                        )
                        % f
                        == 0
                    )
                count += 1
    return count


def hexagon(H):
    support = {
        (i - k, j - k)
        for i in range(H + 1)
        for j in range(H + 1)
        for k in range(H + 1)
        if min(i, j, k) == 0
    }
    assert len(support) == 3 * H * (H + 1) + 1
    assert all(max(abs(x), abs(y), abs(x - y)) <= H for x, y in support)
    return len(support)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    primes = (11, 17, 23, 29, 41, 53, 83, 101, 113)
    print(
        "cusp values, including negative orders",
        *map(sum, zip(*(moments(p) for p in primes))),
    )
    print("principal parts", sum(principal_parts(p) for p in primes))
    print("distinct frequencies", sum(hexagon(h) for h in range(55)))
