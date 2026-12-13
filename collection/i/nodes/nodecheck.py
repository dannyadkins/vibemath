"""Independent finite-field examples of the general-member Hilbert count.

On P^(r+1), specialize each A_j and F_i to a product of hyperplanes.
Their coefficient vectors are distinct points of a rational normal curve.
This tests the split configuration of points and its evaluation rank only.
Python standard library, no file input or output.
"""

from itertools import combinations, product
from math import comb

PRIME = 1009


def compositions(total, variables):
    if variables == 1:
        yield (total,)
    else:
        for power in range(total + 1):
            for rest in compositions(total - power, variables - 1):
                yield (power,) + rest


def intersection(parameters):
    # P^n point whose coordinates are coefficients of the monic polynomial
    # vanishing at the n parameters of the corresponding hyperplanes.
    coefficients = [1]
    for a in parameters:
        coefficients = [(x - a * y) % PRIME for x, y in
                        zip([0] + coefficients, coefficients + [0])]
    return tuple(coefficients)


def evaluation_rank(points, degree):
    exponents = list(compositions(degree, len(points[0])))
    pivots = {}
    for point in points:
        powers = [[pow(x, e, PRIME) for e in range(degree + 1)]
                  for x in point]
        row = []
        for monomial in exponents:
            value = 1
            for column, exponent in enumerate(monomial):
                value = value * powers[column][exponent] % PRIME
            row.append(value)
        for col in range(len(row)):
            if not row[col]:
                continue
            if col not in pivots:
                scalar = pow(row[col], -1, PRIME)
                pivots[col] = [(x * scalar) % PRIME for x in row[col:]]
                break
            scalar = row[col]
            for j, value in enumerate(pivots[col], start=col):
                row[j] = (row[j] - scalar * value) % PRIME
    return len(pivots)


def check(r, m, degrees):
    d, k = sum(degrees), len(degrees)
    block_lengths = (m - 1,) * (r - 1) + (m - d,) + degrees
    blocks = []
    lo = 0
    for length in block_lengths:
        blocks.append(range(lo, lo + length))
        lo += length
    assert lo < PRIME
    points = []
    for first, second in combinations(blocks[r-1:], 2):
        for roots in product(*blocks[:r-1], first, second):
            points.append(intersection(roots))
    count = (d * (m - d) + sum(a*b for a, b in combinations(degrees, 2)))
    assert len(points) == len(set(points)) == count * (m-1)**(r-1)
    series = [1]
    for length in block_lengths[:r-1]:
        series = [x-y for x,y in zip(series+[0]*length, [0]*length+series)]
    def ambient(t):
        return (comb(t+r+1, r+1) if t >= 0 else 0)
    def on_surface(t):
        return sum(c * ambient(t-j) for j, c in enumerate(series))
    def hilbert(t):
        return (on_surface(t) -
                sum(on_surface(t-m+e) for e in block_lengths[r-1:]) +
                k*on_surface(t-m))
    rank = evaluation_rank(points, m)
    if d == 1:
        dimension = r*(r+1)
    else:
        dimension = (r+2)*(r-1) + sum(ambient(e)-1 for e in degrees)
    assert rank == hilbert(m) == ambient(m)-ambient(m-d)-dimension
    assert hilbert(r*(m-2)-1) == len(points)-k
    assert hilbert(r*(m-2)) == len(points)
    print(f'r={r} m={m} degrees={degrees} points={len(points)} rank={rank}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Please enable Python assertions.')
    for example in [(1, 8, (1,)), (1, 9, (1, 2, 2)), (2, 7, (1,)),
                    (2, 8, (1, 1, 1)), (2, 9, (1, 2, 2)), (3, 6, (1, 2)),
                    (4, 5, (1, 1))]:
        check(*example)
