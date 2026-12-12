"""Map each possible specialization at p to power-residue ratios at q."""

from certificate import orbit_polynomials, regular
from flint import nmod_poly, nmod_mat
from functools import lru_cache
from flint import fq_default_ctx
from itertools import product


@lru_cache(None)
def data(p, q):
    assert regular(p)
    g = (p - 1) // 2
    f = next(i for i in range(1, p) if pow(q, i, p) == 1)
    assert f % 2
    field = fq_default_ctx(q, f)
    M = (q**f - 1) // p
    z = (
        next(
            (field.gen() + i) ** M
            for i in range(q)
            if (field.gen() + i) ** M not in (0, 1)
        )
        if f > 1
        else next(field(i) ** M for i in range(2, q) if field(i) ** M != 1)
    )
    log = {z**i: i for i in range(p)}
    e = [z**i + z ** (-i) for i in range(1, g + 1)]

    def sig(row):
        vals = [log[(v / row[0]) ** M] for v in row]
        return vals

    def vec(z):
        return sig([z(u) for u in e])

    C = vec(lambda x: x - 2)
    W = vec(lambda x: (x - 1) ** 3)
    x = nmod_poly([0, 1], p)
    T = 1 + x
    mod = x ** (p - 1)

    def der(h, all_coeffs=False):
        g, b, _ = h.xgcd(mod)
        assert g == 1
        u = h.derivative() * b % mod
        return [int(u[i]) for i in (range(p - 2) if all_coeffs else range(1, p - 2, 2))]

    units = [
        (sum(T**a for a in range(k))) ** 2 * T.pow_mod((p + 1 - k) % p, mod)
        for k in range(2, g + 1)
    ]
    U = [der(u) for u in units]
    complete = nmod_mat([der(u, True) for u in units], p)
    # U_k = (2-eta_k)/(2-eta_1). Their logarithmic derivatives have
    # independent odd coefficients through p-4. Also verify ALL coefficients
    # of the encoded real local units, apart from the final unavailable digit.
    inv = nmod_mat(U, p).inv()

    def form(h):
        m = h.degree()
        H = sum(int(h[j]) * T**j * x ** (m - j) for j in range(m + 1)) * T.pow_mod(
            p - m // 2, mod
        )
        v = nmod_mat([der(H)], p) * inv
        assert v * complete == nmod_mat([der(H, True)], p)
        ex = [int(u) for u in v.tolist()[0]]
        return sig(
            [
                prodfield(
                    [
                        ((z ** (i * k) + z ** (-i * k) - 2) / (z**i + z ** (-i) - 2))
                        ** a
                        for k, a in enumerate(ex, 2)
                    ]
                )
                for i in range(1, g + 1)
            ]
        )

    test = form(x * x - x + 1)
    assert [(3 * u) % p for u in test] == W
    assert z**p == 1 and z != 1 and len(log) == p
    non = [(h.degree(), form(h)) for h in orbit_polynomials(p)]
    assert all(n % 6 == 0 for n, _ in non)
    return f, field, z, C, W, non


def prodfield(values):
    z = 1
    for v in values:
        z *= v
    return z


def targets(p, q):
    f, field, z, C, W, non = data(p, q)
    d = p - (6 if p % 6 == 5 else 8)
    targ = {}
    for mult in product(*(range(d // n + 1) for n, _ in non)):
        k = sum(m * n for m, (n, _) in zip(mult, non)) // 6
        if not 0 < k <= d // 6:
            continue
        for a in range(d // 6 - k + 1):
            for b in range(d // 6 - k - a + 1):
                v = tuple(
                    (a * x + b * y + sum(m * t[i] for m, (_, t) in zip(mult, non))) % p
                    for i, (x, y) in enumerate(zip(C, W))
                )
                targ[(mult, a, b, k + a + b)] = v
    return targ
