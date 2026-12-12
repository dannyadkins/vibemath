"""Independent rank test at 29 using only the Python standard library.

Uses the full divided Fermat equation through degree ten for the graph.
Checks independence modulo the allowable power columns directly.
"""
from math import comb

P = 29
N = 11
# F_29[w], w^2=w-1. The W parameter here is x-w.
O, U, W = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return ((x[0]+y[0]) % P, (x[1]+y[1]) % P)


def mul(x, y):
    a, b = x
    c, d = y
    return ((a*c-b*d) % P, (a*d+b*c+b*d) % P)


def scale(n, x):
    return (n*x[0] % P, n*x[1] % P)


def trace(x):
    return (2*x[0]+x[1]) % P


def times(x, y):
    z = [O]*N
    for i, a in enumerate(x):
        for j in range(N-i):
            z[i+j] = add(z[i+j], mul(a, y[j]))
    return z


def powers(x):
    a = [[U]+[O]*(N-1)]
    for _ in range(P):
        a.append(times(x, a[-1]))
    return a


def divided(center, dx):
    # ((center + dx)^29 - center^29)/29, no term of degree 29 is needed.
    cs = powers([center]+[O]*(N-1))
    change = powers(dx)
    out = [O]*N
    for j in range(1, N):
        co = scale(comb(P, j)//P, cs[P-j][0])
        out = [add(a, mul(co, b)) for a, b in zip(out, change[j])]
    return out


def graph():
    b = (1, -1)
    dx = [O, U]+[O]*(N-2)
    dy = [O]*N
    xs = divided(W, dx)
    inverse = powers([b]+[O]*(N-1))[2][0]  # b^(-28)=b^2
    for i in range(1, N):
        err = add(xs[i], divided(b, dy)[i])
        dy[i] = mul(inverse, scale(-1, err))
    assert all(add(x, y) == O for x, y in zip(xs, divided(b, dy)))
    dx[0], dy[0] = W, b
    return powers(dx), powers(dy)


def kernel_rows(rows, dimension):
    # First dimension columns are the allowed log directions.
    for k in range(dimension):
        j = next(j for j in range(k, len(rows)) if rows[j][k])
        rows[k], rows[j] = rows[j], rows[k]
        inv = pow(rows[k][k], -1, P)
        rows[k] = [v*inv % P for v in rows[k]]
        for j in range(k+1, len(rows)):
            a = rows[j][k]
            rows[j] = [(x-a*y) % P for x, y in zip(rows[j], rows[k])]
    return [row[dimension:] for row in rows[dimension:]]


def constraints():
    x, y = graph()
    equations = []
    for r in range(1, P-1):
        t = pow(r+1, -1, P*P)
        u = t*pow(1-t, r, P*P) % (P*P)
        assert (u**P-u) % (P*P)
        rows = []
        for i in range(1, P):
            j = i*r % P
            k = P-i-j
            if k < 1:
                continue
            row = [u**i*pow(1-t, -(r*i//P), P)*i**l % P for l in range(2, 13)]
            for a, sign, cap in ((i, 1, 23), (j, (-1)**(j-1), 11), (k, (-1)**(i-1), 7)):
                row.extend((sign*(a == m)) % P for m in range(1, cap+1))
            # y^(j-29) = y^j/y(0)^29 through degree ten.
            num = times(x[i-1], y[j])
            for a in num:
                v = mul(a, (1, -1))
                row.extend([trace(v), trace(mul(v, W))])
            rows.append(row)
        assert len(rows) == 14
        equations.extend(kernel_rows(rows, 11))
    assert len(equations) == 81 and all(len(x) == 63 for x in equations)
    return equations


def high_cusp(rows, m):
    """At n=1 the last nonzero coefficient in the big cusp has index m.
    Include the highest possible terms from the integrated binomial series.
    Check elimination with the target column last, allowing other dependencies.
    """
    left = 23-m
    power_columns = []
    for j in range(1, P):
        for a in range(1, m+1):
            if a+P*j <= (j+1)*m:
                power_columns.append((a, j))
    system = []
    for k, row in enumerate(rows):
        r = 1+k//3
        test = (row[:m-1]+row[23:23+left]+row[34:34+left//2]
                +row[41:41+2*(left//2)])
        for a, j in power_columns:
            # p^j times the coefficient of S_(a+pj), reduced modulo p.
            coeff = pow(a, -1, P)
            for level in range(1, j+1):
                coeff = -coeff*(r*a-P*level)*pow(level, -1, P) % P
            test.append(row[a-1]*coeff % P)
        system.append(test+[row[m-1]])
    pivots = []
    for column in zip(*system):
        v = list(column)
        for pos, base in pivots:
            ratio = v[pos]*pow(base[pos], -1, P) % P
            v = [(a-ratio*b) % P for a, b in zip(v, base)]
        if any(v):
            pivots.append((next(i for i, x in enumerate(v) if x), v))
    # The vector left by the last step is the target modulo all other columns.
    assert any(v)
    return len(system[0]), len(pivots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rows = constraints()
    assert kernel_rows([row[:] for row in rows], 63) == [[]]*18
    print("All 63 columns independent modulo the allowed local directions.")
    for m in range(15, 24):
        print("Last first-digit index, columns and rank:", m, *high_cusp(rows, m))
