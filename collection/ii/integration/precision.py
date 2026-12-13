"""A finite instance of the disk subdivision and interpolation proof.

The integrand is 1/(1+2^(2L)(t-1/3)^2).  Its complex poles have the
same projection onto the real axis.  The rational quadrature has a
separate error check using the arctangent formula.
"""

from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


@lru_cache(None)
def rule(m):
    out = []
    for i in range(m + 1):
        coefficients = [1]
        denominator = 1
        for j in range(m + 1):
            if j == i:
                continue
            # basis polynomial with factor (m t - j)/(i-j)
            denominator *= i - j
            coefficients = [
                m * x - j * y for x, y in zip([0] + coefficients, coefficients + [0])
            ]
        out.append(sum(F(x, (j + 1) * denominator) for j, x in enumerate(coefficients)))
    assert sum(map(abs, out)) <= 6**m
    for j in range(m + 1):
        assert sum(w * F(i, m) ** j for i, w in enumerate(out)) == F(1, j + 1)
    return out


def subintervals(p):
    # Return the left-endpoint numerator and denominator of every retained cell.
    kept = []
    pending = [0]
    omitted = F(0)
    bound = p + 4 + (132 * 3 - 1).bit_length()
    for j in range(bound + 1):
        d = 1 << j
        more = []
        for a in pending:
            # distances from (2a+1)/(2d) to 0, 1, 1/3, measured in units 1/(2d)
            mid = 2 * a + 1
            safe = mid >= 128 and 2 * d - mid >= 128 and abs(3 * mid - 2 * d) >= 384
            if safe:
                kept.append((a, d))
            elif j == bound:
                omitted += F(1, d)
            else:
                more.extend((2 * a, 2 * a + 1))
        assert len(more) <= 2 * 132 * 3
        pending = more
    assert omitted <= F(1, 2 ** (p + 3))
    assert omitted + sum(F(1, d) for a, d in kept) == 1
    return kept, omitted


def atan_small(x, prec):
    assert 0 < x < F(1, 2)
    s = 0
    term = x
    for i in range(prec + 10):
        s += term / (2 * i + 1)
        term *= -x * x
        if abs(term) < F(1, 1 << prec):
            return s, abs(term)
    raise AssertionError


def reference(L, p):
    # pi via Machin, with atan(z) = pi/2 - atan(1/z) for z positive.
    q = 1 << L
    total = 0
    error = 0
    for x, c in ((F(1, 5), 16), (F(1, 239), -4), (F(3, q), -1), (F(3, 2 * q), -1)):
        val, err = atan_small(x, p + 20)
        total += c * val
        error += abs(c) * err
    return total / q, error / q


def run(L, p):
    q = 1 << L
    m = 2
    # On a retained disk, |Im t| <= |Re t - 1/3|. The denominator has
    # real part at least 1, so even a bound of 2 on |f| is conservative.
    while F(4, 15 ** (m + 1)) > F(1, 1 << (p + 3)):
        m += 1
    w = rule(m)
    scale = 1 << (p + 3 * m + 8)
    cells, omitted = subintervals(p)
    total = 0
    for a, d in cells:
        approx = 0
        for j, b in enumerate(w):
            den = (3 * m * d) ** 2
            shift = q * (3 * (a * m + j) - m * d)
            scaled = scale * den // (den + shift * shift)
            approx += b * scaled
        total += approx / d
    answer = total / scale
    budget = omitted + F(4, 15 ** (m + 1)) + F(6**m, scale)
    ref, err = reference(L, p)
    assert abs(ref - answer) <= budget + err
    assert budget + 2 * err < F(1, 1 << p)
    # The unrefined approximation with the same degree misses the peak.
    naive = sum(b / (1 + q * q * (F(j, m) - F(1, 3)) ** 2) for j, b in enumerate(w))
    assert abs(naive - ref) > F(1, 1 << p) + err
    print(
        "pole exponent",
        L,
        "bits",
        p,
        "degree",
        m,
        "intervals",
        len(cells),
        "scaled floor",
        answer * (1 << p) // 1,
        "unrefined control failed as expected",
    )


for case in ((8, 30), (18, 42), (32, 56)):
    run(*case)
