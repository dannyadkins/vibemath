"""Exact tests for the signs in §4 and the two-prime example in §6."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product


def sign(word):
    return (-1)**sum(a > b for i, a in enumerate(word) for b in word[i + 1:])


def sorted_chain(word):
    if len(set(word)) != len(word):
        return Counter()
    return Counter({tuple(sorted(word)): sign(word)})


def add(chain, other, scale=1):
    for face, coefficient in other.items():
        chain[face] += scale * coefficient
        if not chain[face]:
            del chain[face]


def boundary(word):
    chain = Counter()
    if len(word) > 1:
        for i in range(len(word)):
            add(chain, {word[:i] + word[i + 1:]: (-1)**i})
    return chain


def extend(f, chain):
    result = Counter()
    for word, c in chain.items():
        add(result, f(word), c)
    return result


@lru_cache(None)
def defect(word):
    # id - inclusion * sorting - homotopy * boundary
    cycle = Counter({word: 1})
    add(cycle, sorted_chain(word), -1)
    add(cycle, extend(homotopy, boundary(word)), -1)
    return cycle


@lru_cache(None)
def homotopy(word):
    return {(min(word),) + face: c for face, c in defect(word).items()}


def test_chains():
    count = 0
    for size in range(1, 7):
        for word in product(range(4), repeat=size):
            assert extend(boundary, sorted_chain(word)) == extend(sorted_chain, boundary(word))
            assert extend(boundary, homotopy(word)) == defect(word)
            assert all(set(w) <= set(word) for w in homotopy(word))
            count += 1
    print(f"Sorting and the support-preserving chain homotopy checked on {count} lists.")


def comparison(degrees, bits):
    # From tensor cones to a single shifted cone on the alternating cover.
    crossings = sum(d * sum(bits[i+1:]) for i, d in enumerate(degrees))
    return (-1)**(crossings + max(0, sum(bits)-1))


def test_cones():
    count = 0
    for n in range(1, 7):
        for data in product(range(4), repeat=n):
            degrees = [x // 2 for x in data]
            bits = [x % 2 for x in data]
            r = sum(bits)
            start = comparison(degrees, bits)
            for i in range(n):
                k = sum(degrees[:i])
                j = sum(bits[:i])
                after = degrees.copy()
                after[i] += 1
                # Internal differential.
                assert ((-1)**(k + j + bits[i]) * comparison(after, bits)
                        == start * (-1)**(r + k))
                count += 1
                if bits[i] == 0:
                    # Restriction to a new closed part.
                    changed = bits.copy()
                    changed[i] = 1
                    assert ((-1)**(k + j) * comparison(degrees, changed)
                            == start * (-1)**(j + int(r > 0)))
                    count += 1
    print(f"Tensor and shifted cone signs agree on {count} differential terms.")


def reduce_root(terms, m):
    # Reduction modulo Phi_8 or Phi_13 in the power basis.
    coeff = [0] * m
    for i, a in terms:
        coeff[i % m] += a
    if m == 8:
        return tuple(coeff[i] - coeff[i+4] for i in range(4))
    assert m == 13
    return tuple(c - coeff[-1] for c in coeff[:-1])


def verify_character(m, radical, terms, values):
    element = reduce_root(terms, m)
    squared = reduce_root(((i+j, a*b) for i, a in terms for j, b in terms), m)
    assert squared == reduce_root([(0, radical)], m)
    for u, s in values.items():
        conjugate = reduce_root(((i*u, a) for i, a in terms), m)
        assert conjugate == tuple(s * c for c in element)
        assert values[pow(u, -1, m)] == s


def test_images():
    assert -4 * (-1)**3 - 27 * (-2)**2 == -104
    assert all(a**3 - a - 2 for a in (-2, -1, 1, 2))
    left = {1: 1, 3: 1, 5: -1, 7: -1}
    squares = {i*i % 13 for i in range(1, 13)}
    right = {i: 1 if i in squares else -1 for i in range(1, 13)}
    verify_character(8, -2, [(1, 1), (3, 1)], left)
    verify_character(13, 13, list(right.items()), right)
    joint = {(s, a, b) for s in permutations(range(3)) for a in left for b in right
             if sign(s) == left[a] * right[b]}
    for (s, a, b), (t, c, d) in product(joint, repeat=2):
        assert (tuple(s[i] for i in t), a*c % 8, b*d % 13) in joint
    n2 = len({(s, a) for s, a, _ in joint})
    n13 = len({(s, b) for s, _, b in joint})
    assert (n2, n13, len(joint)) == (24, 72, 144)
    assert (tuple(range(3)), 5, 1) not in joint
    print("The two projections have orders 24 and 72. The joint order is 144, of index 12.")


if __name__ == "__main__":
    test_chains()
    test_cones()
    test_images()
