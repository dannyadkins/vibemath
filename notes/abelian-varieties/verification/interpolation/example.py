"""Exhaustive interpolation tests with an involution and the level-four obstruction."""
from itertools import product

def stable_subgroups(n):
    """Generate subgroups of (Z/n)^4 closed under simultaneous coordinate exchange."""
    v = list(product(range(n), repeat=4))
    zero = frozenset([(0, 0, 0, 0)])
    def add(x, y):
        return tuple((a+b) % n for a, b in zip(x, y))
    def exchange(x):
        return (x[1], x[0], x[3], x[2])
    def enlarge(h, x):
        g = h
        for y in (x, exchange(x)):
            if y in g:
                continue
            b = set(g)
            coset = g
            while True:
                coset = frozenset(add(z, y) for z in coset)
                if coset == g:
                    break
                assert b.isdisjoint(coset)
                b.update(coset)
            g = frozenset(b)
        return g
    # Every stable subgroup can be built by adjoining one orbit at a time.
    seen = {zero}
    todo = [zero]
    while todo:
        h = todo.pop()
        assert all(exchange(z) in h for z in h)
        yield h
        for x in v:
            if x not in h:
                k = enlarge(h, x)
                if k not in seen:
                    todo.append(k)
                    seen.add(k)

def check(n):
    a = list(product(range(n), repeat=2))
    def apply(t, x):
        b, c, d, e = t
        return ((b*x[0]+c*x[1]) % n, (d*x[0]+e*x[1]) % n)
    hs = [(h, {v[:2] for v in h}) for h in stable_subgroups(n)]
    count = changed = 0
    for t in product(range(n), repeat=4):
        # Twice the rational trace projection onto the commutant of exchange.
        u = tuple((x+y) % n for x, y in zip(t, reversed(t)))
        tx = {x: apply(t, x) for x in a}
        ux = {x: apply(u, x) for x in a}
        assert all(ux[x[::-1]] == ux[x][::-1] for x in a)
        equivariant = all(tx[x[::-1]] == tx[x][::-1] for x in a)
        for h, domain in hs:
            if not all(x+tx[x] in h for x in domain):
                continue
            count += 1
            changed += not equivariant
            for x in domain:
                dx = tuple(2*y % n for y in x)
                assert dx+ux[x] in h
                if n % 2:
                    assert x+tuple((n+1)//2*y % n for y in ux[x]) in h
    assert changed
    print(f"n={n}, {len(hs)} stable subgroups, {count} fits, {changed} with nonequivariant input")

def obstruction():
    # An equivariant map to the diagonal of E[4]^2 has equal restrictions
    # r to the two axes. Check every 2 by 2 matrix for r on E[4].
    scales = set()
    for a,b,c,d in product(range(4), repeat=4):
        if 2*b % 4 == 2*c % 4 == 0 and 2*(a-d) % 4 == 0:
            scales.add(2*a % 4)
    assert scales == {0, 2}
    print("Possible scalars on the diagonal at level 4:", sorted(scales))

if __name__ == "__main__":
    for level in (2, 3, 4):
        check(level)
    obstruction()
