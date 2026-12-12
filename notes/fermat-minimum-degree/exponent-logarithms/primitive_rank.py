"""Compare parameter choices on four examples with at least six blocks."""

from flint import nmod_mat
from eleventh import weights


def check(p):
    matrices = []
    for r in (2, 3, 4):
        moves = weights(p, r, 8)
        rows = list(zip(*(m[1:] for m in moves)))
        matrices.append(rows)
        profile = [
            nmod_mat([list(row) for M in matrices for row in M[:j]], p).rank()
            for j in range(1, 5)
        ]
        assert profile == [1, 2, 3, 4 if r == 2 else 5]
        print("rank", p, r, profile, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for p in (311, 331, 641, 997):
        check(p)
