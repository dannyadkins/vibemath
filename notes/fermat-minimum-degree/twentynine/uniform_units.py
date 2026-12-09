"""Rank test on quadratic Fermat divisors from five explicit Hilbert characters."""

import argparse
from math import isqrt


def generators(p):
    """Each character is an XOR of intervals restricted to one residue class."""
    g = p // 2
    yield [(g, 1, 0)]
    yield [(g, 3, (p * 2) % 3)]
    for k in (1, 3, 5):
        yield [(g, k, p * pow(2, -1, k) % k), ((p - k) // 4, k, p * pow(4, -1, k) % k)]


def log_values(prime):
    g = prime // 2
    terms = list(generators(prime))
    values = [0] * (g + 1)
    for j in range(g, 0, -1):
        raw = sum(
            (sum(j <= hi and j % k == a for hi, k, a in mask) % 2) << i
            for i, mask in enumerate(terms)
        )
        values[j] = raw ^ (values[2 * j] if 2 * j <= g else 0)
        for h, k in enumerate((1, 3, 5), 2):
            assert (values[j] >> h) & 1 == int((prime - 2 * j) % k == 0)

    return values


def project_digits(vector, values, width):
    g = len(values) - 1
    result = 0
    while vector:
        bit = vector & -vector
        k, i = divmod(bit.bit_length() - 1, g)
        result ^= values[i + 1] << (width * k)
        vector ^= bit
    return result


def ranks(p):
    g = p // 2
    masks = list(generators(p))

    def digit(i):
        return sum(
            (sum(i <= hi and i % k == a for hi, k, a in terms) % 2) << h
            for h, terms in enumerate(masks)
        )

    def doubling(i):
        value = 0
        while i <= g:
            value ^= digit(i)
            i *= 2
        return value

    def sum_at_scale(scale):
        value = 0
        for h, terms in enumerate(masks):
            for hi, k, a in terms:
                residue = a * pow(scale, -1, k) % k
                count = (hi // scale + (-residue % k)) // k
                value ^= (count % 2) << h
        return value

    torus = 0
    for t in range(g.bit_length()):
        torus ^= sum_at_scale(1 << t)
    return (
        digit(1) != digit(g) and doubling(1) != digit(g),
        digit(2) != 0 and doubling(2) != 0,
        torus != 0 and sum_at_scale(1) != 0,
    )


def audit(p):
    """Independently check the symbols by reciprocity and the ranks by local jets."""
    from contextlib import redirect_stdout
    from io import StringIO

    import selmer_sieve as sieve
    from flint import fmpz_poly
    from unit_sieve import hilbert_projection

    sieve.P = p
    sieve.G = g = p // 2
    for func in (
        sieve.simple_columns,
        sieve.columns,
        sieve.effective_count,
        sieve.places,
        sieve.permutation_orbit,
    ):
        func.cache_clear()
    x = fmpz_poly([0, 1])
    defining = x**p - 2
    target_norms = {1: 1, 3: 5, 5: 25}
    tests = []
    for k, target in target_norms.items():
        candidates = [1 + x**k + sign * x ** ((p + k) // 2) for sign in (-1, 1)]
        selected = next(u for u in candidates if defining.resultant(u) == target)
        tests.append(selected)
        if k == 1:
            five = next(u for u in candidates if defining.resultant(u) == 5)
    # Replace the norm-five factor by its product with the norm-five factor at k=1.
    # The result is a virtual unit; the analytic mask changes by the k=1 mask.
    polys = [x - 1, tests[0], five, tests[1], tests[2]]
    data = {
        "factors": [
            [[i, int(c)] for i, c in enumerate(pol.coeffs()) if c] for pol in polys
        ],
        "products": [[0], [1], [2, 3], [4]],
    }
    project = hilbert_projection(p, data)
    masks = list(generators(p))

    def expected_digit(j):
        bits = [
            sum(j <= hi and j % k == a for hi, k, a in terms) % 2 for terms in masks
        ]
        a, b, u, v, w = bits
        return a | (u << 1) | ((v ^ u) << 2) | (w << 3) | (b << 4)

    for j in range(1, g + 1):
        vector = (1 << (j - 1)) ^ ((1 << (2 * j - 1)) if 2 * j <= g else 0)
        assert project(vector) == expected_digit(j), (p, j)
    for divisor in sieve.divisors(2):
        columns = [
            project(column)
            for point, multiplicity in divisor
            for column in sieve.columns(point, multiplicity, True)
        ]
        torus = any(point[0] == 2 for point, _ in divisor)
        expected_rank = 0 if torus and p % 120 in (1, 49) else 2
        assert len(sieve.basis(columns)) == expected_rank, (p, divisor)
    with redirect_stdout(StringIO()):
        survivors = sieve.check(2, project=project)
    types = [
        sum(len(d) == 2 for d in survivors),
        sum(len(d) == 1 and d[0][1] == 2 for d in survivors),
        sum(d[0][0][0] == 2 for d in survivors),
    ]
    assert types == [m * (not ok) for m, ok in zip((3, 3, 1), ranks(p))], (p, types)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=550)
    parser.add_argument(
        "--audit-through",
        type=int,
        default=0,
        help="recompute characters and all seven disks",
    )
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    failed, count = [], 0
    for p in range(11, args.through + 1, 2):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        if p <= args.audit_through:
            audit(p)
        tests = ranks(p)
        if p % 6 == 5 or p % 60 == 7:
            assert all(tests)
        assert tests[1]
        if p % 12 == 7:
            assert tests[2]
        if not all(tests):
            failed.append(p)
        count += 1
    print(f"{count - len(failed)} of {count} exponents pass the local tests.")
    if len(failed) <= 100:
        print("Remaining exponents", failed)
