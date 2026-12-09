"""Tate pairing sieve for rational points of F_29/S_3 at q = -1 modulo 29.

Requires NumPy and python-flint. Field elements encode x+y*w as x+q*y.
All determinants and logarithms in the certificate are finite-field operations.
"""

from itertools import chain, permutations
from math import comb

import numpy as np
from flint import fmpz, fmpz_mpoly_ctx

P = 29
FACTORS = (2, 3, 4, 8)
INDICES = np.arange(P)
TABLE = np.array(
    [[(-1) ** i * comb(k, i) if i <= k else 0 for i in range(P)] for k in range(15, P)],
    dtype=np.int64,
)


class ResidueField:
    def __init__(self, q):
        assert fmpz(q).is_prime() and (q + 1) % P == 0 and (q + 1) % (P * P) != 0
        self.q = q
        self.order = q * q - 1
        nonsquare = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) != 1)

        self.nonsquare = nonsquare

        def multiply(a, b):
            x, y = a % q, a // q
            z, w = b % q, b // q
            return (x * z + nonsquare * y * w) % q + q * ((x * w + y * z) % q)

        def power(a, k):
            v = 1
            while k:
                if k % 2:
                    v = multiply(v, a)
                a = multiply(a, a)
                k //= 2
            return v

        factors = [int(ell) for ell, _ in fmpz(self.order).factor()]
        gen = next(
            a
            for a in range(q + 1, q * q)
            if all(power(a, self.order // ell) != 1 for ell in factors)
        )
        self.exp = np.empty(self.order, dtype=np.int64)
        v = 1
        for i in range(self.order):
            self.exp[i] = v
            v = multiply(v, gen)
        assert v == 1 and len(np.unique(self.exp)) == self.order
        self.log = np.full(q * q, -1, dtype=np.int64)
        self.log[self.exp] = np.arange(self.order)
        self.m = (q + 1) // P
        a, b, z = fmpz_mpoly_ctx.get(("a", "b", "z")).gens()
        norm = (z**self.m - a).resultant((1 - z) ** self.m - b, 2)
        self.terms = [
            (int(i), int(j), int(c) % q) for (i, j, _), c in norm.terms() if int(c) % q
        ]

    def coefficients(self, t):
        q, N = self.q, self.order
        inv = pow(P, -1, q - 1)
        a, b = pow(t, inv, q), pow((1 - t) % q, inv, q)
        assert a and b
        aa = int(self.log[a]) * q + INDICES[:, None] * (N // P)
        bb = int(self.log[b]) * q + INDICES[None, :] * (N // P)
        columns = []
        for i, j, c in self.terms:
            values = self.exp[(i * aa + j * bb) % N]
            columns.append(((values % q) * c % q + q * ((values // q) * c % q)).ravel())
        return np.array(columns).T.copy()

    def determinant_logs(self, matrices):
        """Log determinant of each 6 x 6 matrix; -1 denotes a zero."""
        q, N = self.q, self.order
        M = matrices.copy()
        batch = np.arange(len(M))
        logdet = np.zeros(len(M), dtype=np.int64)
        singular = np.zeros(len(M), dtype=bool)
        for j in range(6):
            col = M[:, j:, j]
            absent = ~col.any(axis=1)
            singular |= absent
            pivots = j + (col != 0).argmax(axis=1)
            old = M[:, j, :].copy()
            M[:, j, :] = M[batch, pivots, :]
            M[batch, pivots, :] = old
            pivot = M[:, j, j].copy()
            pivot[absent] = 1
            logdet += (N // 2) * (pivots != j) + self.log[pivot]
            if j == 5:
                continue
            b, c = M[:, j + 1 :, j, None], M[:, None, j, j + 1 :]
            values = self.exp[
                (self.log[b] + self.log[c] - self.log[pivot][:, None, None]) % N
            ]
            values[(b == 0) | (c == 0)] = 0
            tail = M[:, j + 1 :, j + 1 :]
            tail[:] = (tail % q - values % q) % q + q * ((tail // q - values // q) % q)
        return np.where(singular, -1, logdet % N)

    def orbit_grid(self, s, b, c, coefficients):
        """Six orderings of the cubic roots, counted with multiplicity."""
        q = self.q
        I = np.eye(3, dtype=np.int64)
        O = np.zeros_like(I)
        extension = max(b, c) >= q

        def product(A, B):
            if not extension:
                return A @ B % q
            A0, A1 = A % q, A // q
            B0, B1 = B % q, B // q
            return (A0 @ B0 + self.nonsquare * (A1 @ B1)) % q + q * (
                (A0 @ B1 + A1 @ B0) % q
            )

        def subtract(A, B):
            return (
                ((A % q - B % q) % q + q * ((A // q - B // q) % q))
                if extension
                else (A - B) % q
            )

        Z = np.array([[0, 0, c], [1, 0, subtract(0, b)], [0, 1, s]], dtype=np.int64)
        X = np.block(
            [
                [O, subtract(subtract(s * Z, product(Z, Z)), b * I)],
                [I, subtract(s * I, Z)],
            ]
        )
        Z = np.block([[Z, O], [O, Z]])
        Y = subtract(subtract(s * np.eye(6, dtype=np.int64), X), Z)

        def powers(v):
            out = [np.eye(6, dtype=np.int64)]
            for _ in range(self.m):
                out.append(product(out[-1], v))
            return out

        a, y, z = powers(subtract(0, X)), powers(subtract(0, Y)), powers(Z)
        monomials = np.array(
            [
                product(product(a[i], y[j]), z[self.m - i - j]).ravel()
                for i, j, _ in self.terms
            ]
        )
        if extension:
            mats = product(coefficients, monomials).reshape(P * P, 6, 6)
        else:
            mats = (
                (coefficients % q @ monomials) % q
                + q * ((coefficients // q @ monomials) % q)
            ).reshape(P * P, 6, 6)
        return self.determinant_logs(mats).reshape(P, P)

    def point_grid(self, xlog, ylog, coefficients):
        q, N = self.q, self.order
        powers = [(i * xlog + j * ylog) % N for i, j, _ in self.terms]
        v = self.exp[(self.log[coefficients] + np.array(powers)) % N]
        values = (v % q).sum(axis=1) % q + q * ((v // q).sum(axis=1) % q)
        return self.log[values].reshape(P, P)

    def reference(self, coefficients):
        w = self.order // 6
        a = self.point_grid(w, -w, coefficients)
        b = self.point_grid(-w, w, coefficients)
        return None if np.any(a < 0) or np.any(b < 0) else (a + b) % P


def jets(grid, r):
    values = grid[(INDICES[:, None] - r * INDICES[None, :]) % P, INDICES[None, :]].sum(
        axis=1
    )
    return TABLE @ (values % P) % P


def check_norm(field):
    """Compare the orbit determinant with six separate function evaluations."""
    q, n = field.q, field.order

    def add(x, y):
        return (x % q + y % q) % q + q * ((x // q + y // q) % q)

    def neg(x):
        return (-x % q) + q * ((-(x // q)) % q)

    def mul(x, y):
        return int(field.exp[(field.log[x] + field.log[y]) % n]) if x and y else 0

    coef = field.coefficients(3)
    for x in (2, q):
        for y in range(2, 12):
            z = add(1, neg(add(x, y)))
            if len({x, y, z}) != 3 or not z:
                continue
            b = add(add(mul(x, y), mul(y, z)), mul(z, x))
            c = mul(mul(x, y), z)
            determinant = field.orbit_grid(1, b, c, coef)
            nonzero = np.ones_like(determinant, dtype=bool)
            direct = np.zeros_like(determinant)
            for u, v, w in permutations((x, y, z)):
                grid = field.point_grid(
                    field.log[neg(u)] - field.log[w],
                    field.log[neg(v)] - field.log[w],
                    coef,
                )
                nonzero &= grid >= 0
                direct += grid
            assert (nonzero == (determinant >= 0)).all() and nonzero.any()
            difference = (determinant[nonzero] - direct[nonzero]) % n
            assert (difference == difference[0]).all()
            break
        else:
            raise AssertionError("no usable test triple")


def quotient_points(q):
    """Free affine charts on weighted projective (s1,s2,s3), except two centers."""
    for s, b, c in chain(
        ((1, b, c) for b in range(q) for c in range(q)),
        ((0, u, u) for u in range(1, q)),
    ):
        h, j, k = 3, s, (s * s - 2 * b) % q
        for _ in range(3, P + 1):
            h, j, k = j, k, (s * k - b * j + c * h) % q
        if k == 0:
            yield s, b, c


def reference_profiles(field, coefficients):
    table = field.reference(coefficients)
    assert table is not None
    return np.array([jets(table, r) for r in FACTORS])


def rational_reductions(q, probes=(3, 4, 2)):
    field = ResidueField(q)
    check_norm(field)
    points = list(quotient_points(q))
    remaining = {a: {pt for pt in points if pt[2]} for a in (0, 3)}
    for t in probes:
        coef = field.coefficients(t)
        ref = reference_profiles(field, coef)
        if t == 3:
            assert (ref[:, 4] != 0).all() and not ref[:, 5:].any()
            print(q, "reference digits at order 19", list(map(int, ref[:, 4])))
        for pt in set.union(*remaining.values()):
            grid = field.orbit_grid(*pt, coef)
            if np.any(grid < 0):
                continue
            prof = np.array([jets(grid, r) for r in FACTORS])
            for a, keep in remaining.items():
                if ((prof - a * ref) % P).any():
                    keep.discard(pt)
    assert (
        set(remaining[0]) == ({(1, 67, 260)} if q == 347 else set())
        and not remaining[3]
    )
    assert sum(c == 0 for s, b, c in points) == 14 and len(points) + 2 == q + 1
    print(q, "cusp branch:", 15 + len(remaining[0]), "cube-root branch: 1")
    return remaining


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for prime in (173, 347):
        rational_reductions(prime)
