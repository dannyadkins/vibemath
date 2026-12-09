"""Match binary residue divisors of degrees 16 and 18 to their reductions at 29."""

from collections import Counter
from functools import cache

from flint import nmod_poly

from subgroup_disks import classify, sieve, transposition_fibers


@cache
def character(coefficients):
    phi = nmod_poly([1] * 29, 2)
    exponent = (2**28 - 1) // 29
    value = nmod_poly(list(coefficients), 2).pow_mod(exponent, phi)
    zeta = nmod_poly([0, 1], 2)
    return next(k for k in range(29) if zeta.pow_mod(k * exponent % 29, phi) == value)


@cache
def place_character(place, i):
    n, xyz = place
    field = sieve.field(n)
    x, y = xyz[i], xyz[(i + 1) % 3]
    coefficients = [1]
    for _ in range(n):
        coefficients = [
            field.product(x, left) ^ field.product(y, right)
            for left, right in zip(coefficients + [0], [0] + coefficients)
        ]
        x, y = field.product(x, x), field.product(y, y)
    assert set(coefficients) <= {0, 1}
    return character(tuple(coefficients))


def matches(divisor):
    degree = sum(m * place[0] for place, m in divisor)
    digits = [
        sum(m * place_character(place, i) for place, m in divisor) % 29
        for i in range(3)
    ]
    result = []
    for fixed in range(3):
        if transposition_fibers(divisor, fixed)[1]:
            continue
        # The quotient has a zeros, b ones and m poles at the exponent prime.
        for a in range(degree // 2 + 1):
            for m in range(degree // 2 - a + 1):
                b = degree // 2 - a - m
                cusps = [a] * 3
                cusps[fixed] = 2 * m
                if all(
                    (2 * digits[i] - degree - cusps[i] + cusps[(i + 1) % 3]) % 29 == 0
                    for i in range(3)
                ):
                    result.append((fixed, a, b, m))
    return result


def verify_degree_sixteen(direction):
    disks = sieve.check(16, direction)
    assert len(disks) == 27
    histogram = Counter()
    inert = []
    for divisor in disks:
        cases = matches(divisor)
        histogram[len(cases)] += 1
        if not cases:
            assert len(divisor) == 1 and divisor[0][0][0] == 16
        elif len(divisor) == 1 and divisor[0][0][0] == 16:
            inert.append({(a, b, m) for _, a, b, m in cases})
    assert histogram == {0: 3, 1: 3, 2: 6, 3: 15}
    assert inert == [{(1, 4, 3), (3, 1, 4)}] * 3
    print("Possible standard patterns per binary disk:", dict(sorted(histogram.items())))
    print("In the three surviving degree-16 residue places:", sorted(inert[0]))


def verify_degree_eighteen(direction):
    disks = sieve.check(18, direction)
    assert len(disks) == 145
    histogram = Counter()
    excluded = Counter()
    for divisor in disks:
        status = classify(divisor, 18, direction)
        if status == "excluded":
            continue
        assert status == "transposition"
        cases = matches(divisor)
        histogram[len(cases)] += 1
        if not cases:
            excluded[tuple((place[0], m) for place, m in divisor)] += 1
    assert histogram == {0: 6, 1: 33, 2: 33, 3: 60, 12: 1}
    assert excluded == {((1, 2), (16, 1)): 3, ((2, 1), (16, 1)): 3}
    print("Admissible patterns in the 133 degree-18 disks:", dict(sorted(histogram.items())))


def verify():
    assert [character(q) for q in ((0, 1), (1, 1), (1, 1, 1))] == [1, 15, 1]
    cubic = sieve.places(3)
    assert len(cubic) == 2
    assert all((2 * sum(place_character(pt, i) for i in range(3)) - 9) % 29 for pt in cubic)
    direction = sieve.selmer_line()
    verify_degree_sixteen(direction)
    verify_degree_eighteen(direction)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
