"""Check the possible quartic of constant 3465 with four 3-adically small roots."""

from functools import lru_cache
from math import factorial


def split_three(n):
    """Split a nonzero integer into its unit part and its 3-adic valuation."""
    assert n != 0
    exponent = 0
    while n % 3 == 0:
        n //= 3
        exponent += 1
    return n, exponent


def floor_log_three(n):
    exponent = 0
    while 3 ** (exponent + 1) <= n:
        exponent += 1
    return exponent


@lru_cache(None)
def weight(m):
    D = factorial(3 * m + 2) // (2 * factorial(2 * m) * factorial(m))
    unit, exponent = split_three(D)
    scale = 1 + m // 4 - exponent
    assert scale >= 0 and scale - floor_log_three(2 * m) >= -2
    assert m == 4 or m % 4 or scale >= 1
    return unit, scale


@lru_cache(None)
def denominator(m, modulus):
    unit, exponent = split_three((2 * m - 1) * 2 * m * m)
    return pow(unit, -1, modulus), exponent


@lru_cache(None)
def weights(k):
    modulus = 3**k
    values = []
    for m in range(8 * (k + 15)):
        unit, scale = weight(m)
        w = pow(unit, -1, modulus) * 3**scale % modulus if scale < k else 0
        values.append(w)
    while not values[-1]:
        values.pop()
    return tuple(values)


def coefficients(r, k):
    """Scaled coefficients of 3 T_(6r+1)(pi U)/r, with pi^4 = 3."""
    w = weights(k)
    if not r:
        return list(w)
    modulus = 3**k
    result = [0] * len(w)
    result[0] = w[0]
    unit, exponent = 1, 0
    for m in range(1, min(r, len(w))):
        num, v_num = split_three((2 * r - 2 * m + 1) * (2 * r - 2 * m) * (2 * r + m))
        inv_den, v_den = denominator(m, modulus)
        unit = unit * num * inv_den % modulus
        exponent += v_num - v_den
        assert exponent >= 0
        result[m] = w[m] * 3**exponent * unit % modulus
    return result


def lift_factor(r, k, previous):
    modulus = 3**k
    C = coefficients(r, k)
    inv = pow(C[4], -1, modulus)
    G = list(previous)
    for _ in range(8):
        rem = C.copy()
        for j in range(len(rem) - 1, 3, -1):
            v = rem[j]
            if not v:
                continue
            for i in range(4):
                carry = 3 if j % 4 + i >= 4 else 1
                rem[j - 4 + i] = (rem[j - 4 + i] - v * G[i] * carry) % modulus
        if not any(rem[:4]):
            return tuple(G)
        G = [(z + inv * u) % modulus for z, u in zip(G, rem)]
    raise ArithmeticError("The quartic lift did not reach the requested precision.")


def exclude_3465(bound):
    states = {0: (0, 0, 0, 0)}
    # At level k the prior exponents are known modulo 3^(k+1).
    for k in range(1, 43):
        step = 3 ** (k + 1)
        period = 3 * step
        inv = pow(period, -1, 385)
        new = {}
        for r, previous in states.items():
            for digit in range(3):
                a = r + digit * step
                least = a + period * ((-a * inv) % 385)
                if not least:
                    least = 385 * period
                if 6 * least + 1 > bound:
                    continue
                factor = lift_factor(a, k, previous)
                if factor[0] == 1155 % 3**k:
                    new[a] = factor
        states = new
        if not states:
            return k
    raise ArithmeticError("Unresolved quartic exponent classes.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(f"Constant 3465 excluded at ternary precision {exclude_3465(10**22)}.")
