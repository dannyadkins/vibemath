"""Positive orbit costs for calibrated equations. Regenerate the Lean statements."""

from cauchy import blocks, series
from flint import fmpz


def reduce(p, V, r):
    if any(d % 6 for d, *_ in V):
        return None
    blocks = [(d // 6, x, y if r == 2 else 0) for d, _, x, y in V]
    if r == 1:
        blocks.append((1, 0, 1))
    for f in blocks:
        if f[1]:
            break
    else:
        return None
    blocks.remove(f)
    for g in blocks:
        det = (f[1] * g[2] - f[2] * g[1]) % p
        if det:
            break
    else:
        return None
    blocks.remove(g)
    h = pow(det, -1, p)
    a = (-h * g[2] % p, h * g[1] % p)
    b = (h * f[2] % p, -h * f[1] % p)
    return [f, g, *reversed(blocks)], a, b


def verify(p, data, budget=200000):
    L, a, b = data
    N = (p - 7) // 6
    count = 0
    k = len(L)

    def visit(i, cap, X, Y):
        nonlocal count
        if i == k:
            count += 1
            if count > budget:
                raise TimeoutError
            m = L[0][0] * ((a[0] * X + a[1] * Y) % p) + L[1][0] * (
                (b[0] * X + b[1] * Y) % p
            )
            return cap < m or (cap + 1 == N and m == 0)
        d, x, y = L[i]
        for n in range(cap // d + 1):
            if not visit(i + 1, cap - n * d, X + n * x, Y + n * y):
                return False
        return True

    try:
        ok = visit(2, N - 1, 0, 0)
    except TimeoutError:
        return None, count
    return ok, count


def check(p, V):
    for r in [1, 2]:
        data = reduce(p, V, r)
        if data is None:
            continue
        ok, count = verify(p, data)
        if ok:
            return r, count, data
    return 0, 0, None


def lean(p, V, r):
    L, a, b = reduce(p, V, r)
    return f"""theorem large_{p} : Bound {p} {(p - 7) // 6} {L} := by
  apply certificate (r := {a}) (s := {b})
  decide +kernel

#print axioms large_{p}

"""


def run(write=False):
    from pathlib import Path

    file = Path(__file__).with_name("NinthCertificates.lean")
    start = "-- Calibrated rows above 1000"
    content = file.read_text()
    original = content.split(start)[0].removesuffix("end FermatNinth\n")
    results = (
        original
        + start
        + "\nset_option maxHeartbeats 100000000\nset_option maxRecDepth 32768\n\n"
    )
    successes = [[], [], []]
    total = 0
    for p in range(1003, 5000, 6):
        if not fmpz(p).is_prime():
            continue
        T, inv, B = series(p)
        if not all(B[2 : p - 2 : 2]):
            continue
        V, C = blocks(p, T, inv, B)
        r, n, data = check(p, V)
        successes[r].append(p)
        if r:
            results += lean(p, V, r)
            total += n
            print(p, len(V), r, n, *C, flush=True)
    results += "end FermatNinth\n"
    print("unresolved", len(successes[0]), "leaves", total)
    for r in (1, 2):
        print(r, len(successes[r]), ", ".join(map(str, successes[r])))
    if write:
        file.write_text(results)
    else:
        assert content == results


if __name__ == "__main__":
    run()
