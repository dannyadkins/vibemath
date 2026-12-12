"""Exhaust the split-prime polynomial tests. Run in this folder with python-flint and a C++17 compiler."""

from math import comb, prod
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from power_classes import targets, data
from flint import nmod_poly, fq_default_poly_ctx, fq_default_ctx, fmpz_mod_poly_ctx


def cubic_possible(poly, q):
    # Every root has to occur in a triple, permitting repeated values.
    for f, m in sorted(poly.factor()[1], key=lambda v: -v[0].degree()):
        K = fq_default_ctx(
            modulus=fmpz_mod_poly_ctx(q)([int(t) for t in f.coeffs()]), var="w"
        )
        X = K.gen()
        R = fq_default_poly_ctx(K)
        Y = R.gen()
        H = R([int(t) for t in poly.coeffs()])
        assert H(X) == 0
        A = R([0])
        B = R([0])
        L = R([X]) * Y
        M = Y**2 + R([X**2 - 4])
        for c in reversed(poly.coeffs()):
            A, B = (R([int(c)]) - B * M) % H, (A - B * L) % H
        if H.gcd(A**2 - L * A * B + M * B**2).degree() == 0:
            return False
    return True


def solve(executable, p, q, expected):
    g = (p - 1) // 2
    k = (p - 6) // 6 - (p % 6 == 1)
    h = (q - 1) // p
    T = targets(p, q)
    f, F, z, *_ = data(p, q)
    assert f == 1 and q == h * p + 1
    eta = [int(z**i + z ** (-i)) for i in range(1, g + 1)]
    assert len(set(eta)) == g
    rows = {}
    for i, (key, v) in enumerate(T.items()):
        # Pad smaller divisors with copies of the rational sixth-root orbit.
        if key[-1] != k:
            continue
        a = [int(z ** (pow(h, -1, p) * b % p)) for b in v]
        rows[i] = a

    def run(entries):
        inp = "".join(
            " ".join(map(str, [i, q, g, k, h, *eta, *vec])) + "\n"
            for i, vec in entries.items()
        )
        res = subprocess.run(
            [executable], input=inp, capture_output=True, text=True, check=True
        )
        size = len(entries) * sum(comb(g, j) for j in range(k + 1))
        assert (
            res.stderr.strip()
            == f"{size} supports, {len(res.stdout.splitlines())} polynomials"
        )
        for line in res.stdout.splitlines():
            i, *v = map(int, line.split())
            assert len(v) == g and v.count(0) <= k
            assert all(
                u == 0 or pow(u, h, q) == pow(b, h, q) for u, b in zip(v, entries[i])
            )
            yield i, v

    # The positive controls exercise both the meet-in-the-middle branch and
    # the case where a zero evaluation has to be removed.
    W = [pow(a - 1, 3 * k, q) for a in eta]
    cusp = [(a - eta[0]) * pow(a - 1, 3 * (k - 1), q) % q for a in eta]
    controls = {-1: W, -2: [1] + cusp[1:]}
    seen = set()
    for i, v in run(controls):
        row = W if i == -1 else cusp
        if v == row:
            seen.add(i)
    assert seen == set(controls)
    x = nmod_poly([0, 1], q)
    F = prod(x - a for a in eta)
    basis = [F // (x - a) * pow(int(F.derivative()(a)), -1, q) for a in eta]
    assert cubic_possible((x - 1) ** (3 * k), q)
    count = 0
    parity = 0
    for i, v in run(rows):
        count += 1
        H = sum(b * u for b, u in zip(basis, v))
        assert H.degree() <= 3 * k - 2 * v.count(0)
        assert [int(H(a)) for a in eta] == v
        if (3 * k - H.degree()) % 2:
            parity += 1
            continue
        assert H.degree() == 3 * k
        assert not cubic_possible(H, q), (p, i, H)
    assert (len(T), len(rows), count, parity) == expected
    print(
        p,
        q,
        "patterns, padded patterns, interpolants, wrong parity:",
        expected,
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "split"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", Path(__file__).with_suffix(".cpp"), "-o", exe],
            check=True,
        )
        solve(exe, 41, 83, (12, 6, 0, 0))
        solve(exe, 43, 173, (110, 54, 363, 2))
        solve(exe, 53, 107, (85, 29, 10, 0))
