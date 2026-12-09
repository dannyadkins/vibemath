"""Four cyclic Jacobian rank tests in the last degree-19 disk on F_29."""

from itertools import permutations

import rank29
from closed_disks import joint_system, possible_log_digits
from quadratic29 import quadratic_supports
from subgroup_disks import LAST_DISK, sieve


def preimages(columns, target):
    basis = rank29.BinaryBasis()
    kernel = []
    for i, column in enumerate(columns):
        relation = basis.add(column, 1 << i)
        if relation:
            kernel.append(relation)
    remainder, representative = basis.reduce(target)
    if remainder:
        return []
    result = [representative]
    for relation in kernel:
        result += [x ^ relation for x in result]
    return result


def cyclic_columns(r):
    """Deep digits for the six permutations in the canonical differential basis."""
    rows = []
    for perm in permutations(range(3)):
        row = []
        for (n, point), multiplicity in LAST_DISK:
            field = sieve.field(n)
            a, b, _ = sieve.chart(point)
            x, y = point[a], point[b]
            dy = field.product(field.power(x, 28), field.power(y, -28))
            columns = [0] * (n * multiplicity)
            for i, (_, weight) in enumerate(rank29.weights(r)):
                ex, ey = weight[perm[a]] - 1, weight[perm[b]] - 29
                value = field.product(field.power(x, ex), field.power(y, ey))
                coefficients = [value]
                if multiplicity == 2:
                    derivative = 0
                    if ex % 2:
                        derivative ^= field.product(
                            field.power(x, ex - 1), field.power(y, ey)
                        )
                    if ey % 2:
                        derivative ^= field.product(
                            field.product(value, field.power(y, -1)), dy
                        )
                    coefficients.append(derivative)
                assert len(coefficients) == multiplicity
                for j, coefficient in enumerate(coefficients):
                    for h in range(n):
                        trace = field.traces[field.product(coefficient, 1 << h)]
                        columns[j * n + h] |= trace << i
            row.extend(columns)
        rows.append(row)
    return rows


def evaluate(row, mask):
    value = 0
    for i in rank29.binary_indices(mask):
        value ^= row[i]
    return value


def verify():
    direction = sieve.selmer_line()
    assert direction == 8790
    dimension, padding = sieve.remove_permutation_fibers(LAST_DISK)
    assert dimension == 2 and padding == list(LAST_DISK[:4])
    offset, shallow = joint_system(LAST_DISK)
    assert possible_log_digits(offset, shallow, direction) == [0]
    deep = [v for pt, m in LAST_DISK for v in sieve.columns(pt, m, False)]
    assert len(sieve.basis(shallow)) == len(sieve.basis(deep)) == 17
    assert possible_log_digits(0, deep, direction) == [0, 3, 5, 6]
    supports = list(quadratic_supports())
    for r, shift in ((2, 24), (3, 12), (4, 20), (8, 4)):
        g_shift, _, known, _, _ = rank29.EXPECTED[r]
        assert rank29.signature(r, 2, g_shift, 2, rank29.G_POLYNOMIAL) == known
        anchors = [
            rank29.doubled_signature(r, rank29.signature(r, 1, shift, 4, poly))
            for poly in supports
        ]
        rows = cyclic_columns(r)
        for mask in (3, 5, 6):
            target = sum(direction << (14 * k) for k in rank29.binary_indices(mask))
            lifts = preimages(deep, target)
            assert len(lifts) == 4
            for lift in lifts:
                images = [evaluate(row, lift) for row in rows]
                differences = [x ^ images[0] for x in images[1:]]
                assert len(sieve.basis(differences)) == 2
                for anchor in anchors:
                    assert len(sieve.basis([known, anchor, *differences])) == 4
        print(
            "r =",
            r,
            "four independent digits for each lift; anchors",
            anchors,
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify()
