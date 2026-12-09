"""Rule out the remaining affine disk on F_13/S_3 by reduction modulo four."""

from functools import lru_cache
from itertools import permutations, product

from local_matrix import has_primitive_kernel


class Ring:
    """Unramified extension modulo four, in the power basis of a monic polynomial."""

    def __init__(self, f, M=4):
        self.f = f
        self.d = len(f)
        self.M = M
        self.size = M ** len(f)
        self.coeffs = lru_cache(None)(self.coeffs)
        self.add = lru_cache(None)(self.add)
        self.mul = lru_cache(None)(self.mul)

    def coeffs(self, x):
        return tuple((x // self.M**i) % self.M for i in range(self.d))

    def enc(self, terms):
        return sum(v % self.M * self.M**i for i, v in enumerate(terms))

    def add(self, x, y):
        return self.enc([i + j for i, j in zip(self.coeffs(x), self.coeffs(y))])

    def neg(self, x):
        return self.enc([-i for i in self.coeffs(x)])

    def mul(self, x, y):
        v = [0] * (2 * self.d - 1)
        for i, a in enumerate(self.coeffs(x)):
            for j, b in enumerate(self.coeffs(y)):
                v[i + j] += a * b
        for k in range(len(v) - 1, self.d - 1, -1):
            for j, a in enumerate(self.f):
                v[k - self.d + j] -= v[k] * a
        return self.enc(v[: self.d])

    def power(self, x, n):
        if n < 0:
            assert self.red(x), "A unit is required for a negative power."
            n %= (2**self.d - 1) * (self.M // 2) ** self.d
        y = 1
        while n:
            if n % 2:
                y = self.mul(x, y)
            n //= 2
            x = self.mul(x, x)
        return y

    def red(self, x):
        return sum((v % 2) << i for i, v in enumerate(self.coeffs(x)))

    def sub(self, x, y):
        return self.add(x, self.neg(y))

    def roots(self, coeff):
        values = []
        for x in range(self.size):
            v = 0
            for k in reversed(coeff):
                v = self.add(self.mul(v, x), k % self.M)
            if not v:
                values.append(x)
        return values


def fibers(b, c, R):
    rt = R.roots([-c, b, -1, 1])
    assert len(rt) == 3
    pts = []
    for X, Y, Z in permutations(rt):
        x = R.mul(R.neg(X), R.power(Z, -1))
        y = R.mul(R.neg(Y), R.power(Z, -1))
        assert R.add(R.power(x, 13), R.power(y, 13)) == 1
        pts.append((R.power(x, 13), R.mul(x, R.power(y, 2))))
    out = []
    while pts:
        pt = pts[0]
        conj = set()
        for i in range(3):
            conj.add(tuple(R.red(R.power(v, 2**i)) for v in pt))
        assert len(conj) == 3
        assert sum(tuple(map(R.red, z)) in conj for z in pts) == 3
        pts = [z for z in pts if tuple(map(R.red, z)) not in conj]
        out.append((R, *pt, 5))
    return out


def series(R, t, v, m, mons):
    def times(A, B):
        C = [0] * m
        for i, a in enumerate(A):
            for j, b in enumerate(B[: m - i]):
                C[i + j] = R.add(C[i + j], R.mul(a, b))
        return tuple(C)

    def spow(A, n):
        if n < 0:
            B = [R.power(A[0], -1)] + [0] * (m - 1)
            for j in range(1, m):
                B[j] = R.neg(R.mul(B[0], times(A, B)[j]))
            return spow(B, -n)
        C = [1] + [0] * (m - 1)
        while n:
            if n % 2:
                C = times(C, A)
            n //= 2
            A = times(A, A)
        return tuple(C)

    T = (t, 1) + tuple([0] * (m - 2))
    U = (R.sub(1, t), R.neg(1)) + tuple([0] * (m - 2))
    rhs = times(T, times(U, U))
    V = [v] + [0] * (m - 1)
    inv = R.power(R.mul(13 % R.M, R.power(v, 12)), -1)
    assert rhs[0] == R.power(v, 13)
    for j in range(1, m):
        V[j] = R.mul(inv, R.sub(rhs[j], spow(V, 13)[j]))
    assert spow(V, 13) == rhs

    @lru_cache(None)
    def fn(i, j):
        return times(spow(T, i), times(spow(V, j), spow(U, -(2 * j // 13))))

    vals = [fn(i, j) for i, j in mons]
    return [[R.coeffs(a[j])[k] for a in vals] for j in range(m) for k in range(R.d)]


def principal(div, k):
    M = k + sum(R.d * m for R, t, v, m in div)
    mons = [
        (i, j)
        for j in range(13)
        for i in range(M // 13 + 2)
        if 13 * i + 3 * j - 13 * (2 * j // 13) <= M and 13 * i + j >= k
    ]
    rows = [r for R, t, v, m in div for r in series(R, t, v, m, mons)]
    if not has_primitive_kernel(rows, 2):
        return 0
    return 2 if has_primitive_kernel(rows, 4) else 1


def classify(div):
    ans = [(k, principal(div, k)) for k in range(13)]
    return [v for v in ans if v[1]]


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    quadratic = Ring((1, 1))
    omega = quadratic.M
    known = [
        (quadratic, quadratic.neg(omega), quadratic.neg(quadratic.power(omega, 2)), 5)
    ]
    assert classify(known) == [(7, 1)]
    cubic = Ring((1, 0, 1))
    lifts = []
    for b, c in product([0, 2], [1, 3]):
        sums = [3, 1, 1 - 2 * b]
        for _ in range(3, 14):
            sums.append(sums[-1] - b * sums[-2] + c * sums[-3])
        if sums[-1] % 4:
            continue
        fiber = fibers(b, c, cubic)
        assert classify(fiber) == [(12, 1)]
        assert classify(fiber + known) == [(6, 1)]
        lifts.append((b, c))
    assert lifts == [(0, 1), (0, 3)]
    print("F_13: neither affine lift modulo four is compatible with rational rank one.")


if __name__ == "__main__":
    verify()
