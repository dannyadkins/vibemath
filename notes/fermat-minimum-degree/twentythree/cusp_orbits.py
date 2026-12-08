"""Logarithm test for a degree-eleven cusp orbit on the Fermat curve of exponent 23."""

from sections import PERMS, WEIGHTS, field

DEEP_DIRECTIONS = (1789, 1797)


def lower_power(weight, depth):
    return weight * depth - ((weight & -weight).bit_length() - 1)


def forced_weights(depth):
    result = set()
    h, k = DEEP_DIRECTIONS
    for perm in PERMS:
        weights = [(w[perm.index(0)], w[perm.index(1)]) for w in WEIGHTS]
        values = [lower_power(i, depth) for i, _ in weights]
        threshold = min(
            max(v for bit, v in enumerate(values) if (mask >> bit) & 1)
            for mask in (h, k, h ^ k)
        )
        result.update(w for w, v in zip(weights, values) if v < threshold)
    return result


def check_cusp_orbits():
    ff = field(11)
    zeta = next(a for a in range(2, 2048) if ff.power(a, 23) == 1)
    # Two Frobenius orbits, each of length eleven, on each of the three axes.
    roots = {ff.power(zeta, 1 << i) for i in range(11)}
    assert len(roots) == 11 and ff.power(zeta, -1) not in roots
    for depth in range(1, 6):
        weights = forced_weights(depth)
        assert len(weights) == (46 if depth == 1 else 48)
        for z in (zeta, ff.power(zeta, -1)):
            for u in range(1, 2048):
                assert any(
                    ff.traces[ff.product(ff.power(z, j - 23), ff.power(u, i))]
                    for i, j in weights
                ), (depth, z, u)
    print(
        "The rank constraints isolate the cusp center in each degree-eleven cusp disk.",
        flush=True,
    )


def check_padded_cusp_orbits():
    """Exclude deformations of a degree-eleven cusp place plus one rational cusp."""
    from functools import cache

    ff = field(11)
    zeta = next(a for a in range(2, 2048) if ff.power(a, 23) == 1)
    all_digits = (1 << 2047) - 1

    @cache
    def trace_mask(z, i, j):
        factor = ff.power(z, j - 23)
        return sum(
            ff.traces[ff.product(factor, ff.power(u, i))] << (u - 1)
            for u in range(1, 2048)
        )

    h, k = DEEP_DIRECTIONS
    plane_supports = [
        [i for i in range(11) if (word >> i) & 1] for word in (h, k, h ^ k)
    ]
    # Vertices of a comparison region have coordinates at most 210. Two primitive
    # recession rays add at most 42 after reducing their coefficients modulo one.
    bound = 252
    orders = [
        [0] + [lower_power(i, depth) for i in range(1, 22)]
        for depth in range(1, bound + 1)
    ]
    for axis in range(3):
        perms = [
            [(w[perm.index(0)], w[perm.index(1)], w[perm.index(axis)]) for w in WEIGHTS]
            for perm in PERMS
        ]
        for z in (zeta, ff.power(zeta, -1)):
            directions = [[trace_mask(z, i, j) for i, j, _ in row] for row in perms]
            big = [[[v[i] for i, _, _ in row] for row in perms] for v in orders]
            small = [[[v[l] for _, _, l in row] for row in perms] for v in orders]
            for s, large_rows in enumerate(big, 1):
                for t, small_rows in enumerate(small, 1):
                    possible = all_digits
                    for a, b, bits in zip(large_rows, small_rows, directions):
                        values = [min(x, y) for x, y in zip(a, b)]
                        threshold = min(
                            max(values[i] for i in support)
                            for support in plane_supports
                        )
                        for x, y, v, mask in zip(a, b, values, bits):
                            if v < threshold:
                                if x > y:
                                    possible = 0
                                    break
                                possible &= mask if x == y else all_digits ^ mask
                        if not possible:
                            break
                    assert not possible, (axis, z, s, t)
    print("All 18 cusp disks with one rational cusp have no rational lift.", flush=True)
