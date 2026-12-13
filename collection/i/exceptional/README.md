# The first exceptional Hodge class

**Series I · The Arithmetic of Hodge Classes** &nbsp; [Collection](../../) · [Paper](index.pdf) · [LaTeX](index.tex) · [Examples](check.py) · [Reverse calculation](verify.py) · [Lean](Progression.lean)

Start with the divisor classes on an abelian variety and take sums and products. Suppose that on some power of the variety these operations miss a rational Hodge class. How many copies might be needed before the first failure?

For a simple complex abelian variety $A$, let $i(A)$ be the least power with such a class and $b(A)$ the least codimension in which one occurs on any power. Take the largest **finite** values $I(g)$ and $B(g)$, respectively, among simple varieties of dimension **at most** $g$. Theorem 1 gives

$$
\log I(g)\sim\log B(g)\sim \frac12\sqrt g\,\log g .
$$

This is unconditional. The examples for the lower bound are absolutely simple varieties with complex multiplication defined over number fields. [Kida and Yanai](https://doi.org/10.4064/aa210515-18-8) proved that every positive first power occurs. The question here fixes a dimension budget and asks for the two largest first occurrences.

## One example

For a CM variety of dimension $1{,}048{,}576$, divisors generate the rational Hodge ring on every power below $2^{7127}$, and fail to generate it at exactly that power. The index is a consequence of the integral relation lattice in [Proposition 4](index.pdf#page=7). Computing the cohomology of all those powers is unnecessary.

An exceptional class can still be algebraic. For the family in Sections 4–6, [Proposition 5](index.pdf#page=8) reduces the rational Hodge conjecture on every power to one nonvanishing test on an irreducible cycle. The argument gives a projector in cohomology. The existence of a cycle passing the test remains open here.

## Proof guide

* [Upper bound](index.pdf#page=2). A fourth tensor can detect a discrepancy between the Hodge group and the full polarization centralizer. Otherwise the Lie algebra projection controls the derived group. A remaining determinant relation is a problem about a transitive signed permutation action. Lemma 2 treats large kernels by a volume bound and small ones by estimating the equations on one rational irreducible constituent.
* [Exact family](index.pdf#page=5). The odd part of a group algebra is a full matrix algebra. One narrow kernel produces a lattice of relations whose shortest vectors can be computed in two norms. On $g=16^k$ the two extremal logarithms differ from the main term by $O(\sqrt g)$.
* [Intermediate dimensions](index.pdf#page=9). A second construction uses the affine group of a prime field. Only one irreducible block contributes to the kernel, and consecutive differences in that block form a geometric progression. Its reduced numerator forces every nonzero integral relation to be large. The resulting lower bound gives the leading constant for all dimension budgets. The sharper additive lower estimate above is for the indicated subsequence.

## Reproduction

Run from the repository root with Python 3.9 or newer and the [pinned Lean dependencies](../../../notes/abelian-varieties/verification/) built.

```sh
python3 collection/i/exceptional/check.py
python3 collection/i/exceptional/verify.py
cd notes/abelian-varieties/verification
lake env bash ../../../collection/i/exceptional/replay.sh
```

The first script uses integer transforms. The second computes the primitive coordinates backwards and checks the affine construction at five primes. The first-power exponents in base two for $k=5,6,7$ are 7,127, 35,776 and 171,997. Both scripts also print the same digest of each first codimension.

The [Lean replay](replay.sh) checks `HodgeIndex.differences` and `HodgeIndex.return_bound`. Given a nonconstant integral block, the return equations, coprimality and a coordinate bound, it proves the divisibility and lower bound used in §7. Field construction, representation theory, asymptotics and the cycle criterion remain written proofs. The paper builds with `tectonic index.tex`.

**13 December 2026.** Danny Adkins directs the project. OpenAI Codex developed the mathematical arguments, including the refinement of the leading constant, and performed the checks.
