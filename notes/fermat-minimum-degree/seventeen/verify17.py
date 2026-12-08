"""Verify the finite reductions and the remaining cusp moment conditions for F_17."""

from collections import Counter
from functools import cache

from local17 import (
    chart,
    class_data,
    differential_series,
    field,
    local_powers,
    places,
    quintic_direction,
    weights,
)


def basis(vectors):
    pivots = {}
    for value in vectors:
        while value and value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return pivots


def remainder(value, pivots):
    for j in sorted(pivots, reverse=True):
        if value >> (j - 1) & 1:
            value ^= pivots[j]
    return value


def divisors(degree):
    points = sum((places(n) for n in range(1, degree + 1)), ())

    def extend(left, start):
        if not left:
            yield ()
            return
        for j in range(start, len(points)):
            point = points[j]
            n = point[0]
            if n > left:
                break
            for m in range(1, left // n + 1):
                for rest in extend(left - m * n, j + 1):
                    yield ((point, m),) + rest

    return extend(degree, 0)


def directions(quotient, level):
    if quotient == 3:
        return class_data(places(2)[0], 1, 3, level)[0] & 255
    return quintic_direction(level)


@cache
def rank_columns(level, joint):
    v = directions(3, level)
    columns = [v << (8 * i) for i in range(6)]
    if joint:
        other = directions(1, level)
        columns.extend(other << (48 + 8 * i) for i in range(6))
    return columns


@cache
def columns(point, multiplicity, joint):
    length = point[0] * multiplicity
    values = class_data(point, 11 // point[0])[1][:length]
    if not joint:
        return values
    other = class_data(point, multiplicity, 1)[1]
    return tuple(a | (b << 48) for a, b in zip(values, other))


def matrix(divisor, level, joint):
    all_columns = rank_columns(level, joint).copy()
    for point, multiplicity in divisor:
        all_columns.extend(columns(point, multiplicity, joint))
    return basis(all_columns)


def valuation(n):
    return (n & -n).bit_length() - 1


@cache
def jet_rows(point, precision):
    n, _ = point
    _, up, vp = local_powers(point, 2, precision, 17)
    rows = [0] * (n * precision)
    for i, series in enumerate(differential_series(point, precision, up, vp, 3)):
        for j in range(precision):
            for k in range(n):
                rows[n * j + k] |= int(series[j, k]) << i
    return rows


def vanishing_rows(point, precision, mask):
    n, xyz = point
    rows = jet_rows(point, precision)
    if 0 not in xyz:
        return [v & mask for v in rows]
    assert n == 1
    a, _, _ = chart(xyz)
    # At a cusp a monomial differential has powers i-1+17l. Drop only rows
    # identically zero in characteristic zero from this support condition.
    return [
        v & mask
        for j, v in enumerate(rows, 1)
        if any(
            mask >> i & 1 and j >= w[a] and (j - w[a]) % 17 == 0
            for i, w in enumerate(weights(3))
        )
    ]


def octic_test(point, small, depth):
    n, xyz = point
    a, b, _ = chart(xyz)
    f = field(n)
    level = min(depth, 2)
    low = matrix(small, level, True)
    assert len(low) == 12 + sum(q[0] * m for q, m in small)
    candidates = set()
    tangent = columns(point, 1, True)
    for u in range(1, 1 << n):
        image = 0
        for i, column in enumerate(tangent):
            if u >> i & 1:
                image ^= column
        if not remainder(image, low):
            candidates.add(u)

    triples = weights(3)
    exponents = [w[a] * depth - valuation(w[a]) for w in triples]
    for target in sorted(set(exponents)):
        if not candidates:
            break
        mask = sum(1 << i for i, v in enumerate(exponents) if v >= target)
        # Beyond 39, l*h-v2(l)>15*h for every h>=1.
        length = max(i for i in range(1, 40) if i * depth - valuation(i) <= target)
        rows = []
        for other, m in small:
            rows.extend(vanishing_rows(other, m * length, mask))
        for i in range(6):
            if mask & (255 << (8 * i)):
                rows.append(mask & (directions(3, 2) << (8 * i)))
        pivots = basis(rows)
        if len(pivots) != len(rows):
            # Only use kernels whose every binary vector lifts 2-adically.
            continue
        for u in list(candidates):
            observed = 0
            for i, w in enumerate(triples):
                if exponents[i] == target:
                    v = f.product(f.power(xyz[b], w[b] - 17), f.power(u, w[a]))
                    observed |= f.traces[v] << i
            if remainder(observed, pivots):
                candidates.remove(u)
    assert not candidates, (point, small, depth, candidates)


def verify():
    assert [directions(k, l) for k in (3, 1) for l in (1, 2)] == [183, 13, 85, 119]
    print("Verified the four congruence directions.", flush=True)
    expected = [
        (7, 7, 0, 0),
        (15, 13, 0, 0),
        (31, 22, 0, 0),
        (63, 34, 0, 0),
        (127, 50, 2, 0),
        (255, 70, 6, 0),
        (991, 95, 17, 6),
        (2463, 125, 35, 18),
        (5407, 161, 71, 42),
        (11295, 203, 125, 78),
    ]
    for degree, counts in enumerate(expected, 2):
        stats = Counter()
        for divisor in divisors(degree):
            stats["total"] += 1
            first = matrix(divisor, 1, False)
            offset = 0
            for point, m in divisor:
                if m % 2:
                    offset ^= class_data(point, 11 // point[0])[0]
            if remainder(offset, first):
                continue
            outside = [(p, m) for p, m in divisor if p[0] > 2]
            if not outside:
                assert all(
                    len(matrix(divisor, level, True)) == degree + 12 for level in (1, 2)
                )
                stats["known"] += 1
                continue
            cusps = [p for p, m in outside if 0 in p[1]]
            if cusps:
                assert len(outside) == 1 and len(cusps) == 1 and outside[0][1] == 1
                point = cusps[0]
                assert point[0] == 8
                small = tuple((p, m) for p, m in divisor if p != point)
                for depth in range(1, 6):
                    octic_test(point, small, depth)
                stats["octic"] += 1
                continue
            # After subtracting the known part, the centered lift is zero
            # modulo four and the rank test forces the same first lift.
            assert all(m % 2 == 0 for p, m in outside)
            assert len(first) == degree + 6
            second = 0
            for p, m in outside:
                if m // 2 % 2:
                    second ^= class_data(p, 1, 3, 2)[0]
            assert remainder(second, matrix(divisor, 2, False)), divisor
            stats["doubled"] += 1
        assert tuple(stats[k] for k in ("total", "known", "doubled", "octic")) == counts
        print(f"Degree {degree}: {counts}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
