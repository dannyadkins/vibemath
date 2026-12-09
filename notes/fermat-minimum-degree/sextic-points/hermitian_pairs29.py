"""Test all rational effective degree-two reductions at the supersingular prime 173."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement
import numpy as np

from hermitian_tate29 import FACTORS, INDICES, P, ResidueField, jets, quotient_points
from quadratic_split29 import Quadratic, quadratic_places

Q = 173
# At global depth eight, lambda^17 kills the reduction of the difference.
FIRST = 17 - 15
PROBES = (3, 4, 2)


def profiles(grid):
    return np.array([jets(grid, r)[FIRST:] for r in FACTORS])


def probe_data(field):
    out = []
    for t in PROBES:
        coef = field.coefficients(t)
        ref = field.reference(coef)
        assert ref is not None
        out.append((coef, profiles(ref)))
    return out


def possible(pt, field, data):
    allowed = {0, 3, 6}
    for coef, ref in data:
        grid = field.orbit_grid(*pt, coef)
        if np.any(grid < 0):
            continue
        # A Frobenius-conjugate point adds the negative logarithms at
        # inverse roots of unity, since q = -1 modulo 29.
        values = profiles(
            (grid - grid[(-INDICES[:, None]) % P, (-INDICES[None, :]) % P]) % P
        )
        allowed = {a for a in allowed if not ((values - a * ref) % P).any()}
        if not allowed:
            break
    return allowed


def quadratic_block(args):
    begin, end = args
    field = ResidueField(Q)
    model = Quadratic(Q)
    assert field.nonsquare == model.D
    data = probe_data(field)
    total = 0
    left = {a: 0 for a in (0, 3, 6)}
    for pt in quadratic_places(model, begin, end):
        total += 1
        assert pt[2]  # all 14 nonstandard cusp orbits are rational here
        for a in possible(pt, field, data):
            left[a] += 1
    return total, left


def rational_pairs():
    field = ResidueField(Q)
    points = list(quotient_points(Q))
    data = probe_data(field)
    values = []
    for point in points + ["C", "W"]:
        row = []
        for coef, ref in data:
            if point == "C" or (point != "W" and not point[2]):
                row.append(0 * ref)
            elif point == "W":
                row.append(3 * ref)
            else:
                grid = field.orbit_grid(*point, coef)
                row.append(None if np.any(grid < 0) else profiles(grid))
        values.append(row)
    left = {a: 0 for a in (0, 3, 6)}
    doubles = {a: 0 for a in left}
    for a in left:
        for i0, j0 in combinations_with_replacement(range(len(values)), 2):
            v, w = values[i0], values[j0]
            if all(
                v[i] is None or w[i] is None or not ((v[i] + w[i] - a * ref) % P).any()
                for i, (_, ref) in enumerate(data)
            ):
                left[a] += 1
                doubles[a] += i0 == j0
    return len(values), left, doubles


def check(jobs):
    stop = Q // 2 + 1
    size = max(1, stop // (jobs * 4))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        blocks = list(
            pool.map(
                quadratic_block,
                [(j, min(j + size, stop)) for j in range(0, stop, size)],
            )
        )
    places = sum(n for n, _ in blocks)
    number, rational, doubles = rational_pairs()
    assert number == Q + 1 and number + 2 * places == Q * Q + 1 + 112 * Q
    retained = {a: sum(row[a] for _, row in blocks) for a in rational}
    assert rational == {0: 131, 3: 27, 6: 19} and retained == {0: 28, 3: 29, 6: 34}
    assert doubles == {0: 15, 3: 0, 6: 1}
    print(
        "rational points",
        number,
        "quadratic places",
        places,
        "rational pairs retained",
        rational,
        "quadratic places retained",
        retained,
        "doubles retained",
        doubles,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    check(parser.parse_args().jobs)
