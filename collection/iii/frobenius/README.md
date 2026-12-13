# Detecting small Galois images by Frobenius

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper · 18 pages](sieve.pdf) · [LaTeX](sieve.tex) · [Checks](#reproducing-the-checks)

A subgroup can span every matrix and still satisfy extra equations. To detect these equations, the paper tests the eigenvalues of Frobenius at places of good reduction. This upgrades the [bound for the associative order](../sparse-orders/) to a bound for the group when the Mumford–Tate group is the full group of symplectic similitudes.

## The group result

[Theorem 1](sieve.pdf) fixes a dimension bound $g$, number-field degree bound $d$ and $\epsilon>0$. Among the geometric classes with full symplectic similitude Mumford–Tate group, remove one exceptional set containing $O_{g,d,\epsilon}(X^\epsilon)$ classes up to stable Faltings height $\log X$.

For any $s$ surviving, pairwise geometrically nonisogenous factors over the same field of degree at most $d$, take their joint adelic image or any closed subgroup $U$ of it of index at most $J$. One integer $m=m(g,d,s,J,\epsilon)$ works at **all primes simultaneously**. The closed commutator of $U$ contains the product of the principal symplectic kernels of level $m$ on the original lattices. The index of $U$ in the integral similitudes with common multiplier is uniformly bounded.

The theorem is unconditional under its stated Hodge group hypothesis. The exceptional set may be infinite. It need not be independent of $\epsilon$.

[Corollary 14](sieve.pdf#page=16) allows one exceptional set across dimension and field-degree bounds in [Pink’s numerical range, Theorem 5.14](https://people.math.ethz.ch/~pink/ftp/AMT-v3.pdf#page=34), which includes dimension two and all odd dimensions. It uses individual openness in that range. The analogous extension to all dimensions in the paper is conditional on individual adelic openness throughout.

## Two tests on fine moduli

* [Theorem 2](sieve.pdf#page=2) counts bounded-degree points at which a scalar-invariant test polynomial vanishes modulo a common large prime power on every eligible small Frobenius. Places above the coefficient prime are omitted.
* [Theorem 3 and Corollary 4](sieve.pdf#page=2) give a good place of norm at most a fixed power of $\log(2X)$ with full signed permutation group on the Frobenius roots, outside $O_\epsilon(X^\epsilon)$ points of multiplicative height at most $X$ with fixed dimension and degree bounds. After a bounded residue extension the roots generate a free abelian group of rank $g+1$ in dimension $g$.

These tests concern fibers with full symplectic similitude Mumford–Tate group on a fixed fine moduli space. Arbitrary twists can add bad reduction at prescribed primes. The group theorem allows twists.

## Referee’s route

1. [Sections 2–3](sieve.pdf#page=3) prove the determinant estimate with missing reductions and the uniform specialization statement. The finite frame cover is used only where its group has order below the residue characteristic.
2. [Sections 4–5](sieve.pdf#page=8) follow one conjugate through a permutation cycle. Linked factors can give a power of a random matrix. The second moment uses the **same slot** at the two auxiliary primes. A separate compactness argument treats high powers of fixed primes.
3. [Sections 6–7](sieve.pdf#page=13) construct the spectral identity, use the order theorem on bounded-index subgroups, and exclude relations between factors. The last step treats independence across primes.

## Reproducing the checks

Run `python3 -B check.py` and `tectonic sieve.tex` in this directory. The [finite tests](check.py) cover 86,832 circuit returns, the closed symmetric root subsets in types $C_1$ through $C_4$, 4,500 valuation checks and 3,375 triples of tensor weights.

From the repository root with the [pinned Lean 4.36.0 environment](../../../notes/abelian-varieties/verification/) prepared, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/frobenius/replay.sh
```

[Sieve.lean](Sieve.lean) verifies the ordered circuit identities, row-loss estimate, two numerical implications and missing-class inequality. [SameSlot.lean](SameSlot.lean) proves the weighted second-moment bound from the diagonal and pair estimates. The [replay script](replay.sh) checks both modules. The finite-field estimates, arithmetic geometry and adelic argument remain written proofs.
