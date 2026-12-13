# Uniform multiplicity for a prescribed set of bad primes

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper](support.pdf) · [LaTeX](support.tex) · [Lean](Support.lean) · [Examples](verticalproduct.py)

Faltings’s finiteness theorem fixes the number field, the dimension and the places where bad reduction is allowed. What if the set of bad places varies without any restriction on its size? There is a uniform bound here when the variety is simple and semistable and the bad support is prescribed **exactly**.

**Assumption.** The paper first uses the bounded-degree truncated Vojta inequality (V) stated on page 1. [Corollary 11](support.pdf#page=14) reduces the qualitative results to its empty-divisor case $(V_0)$. This is a case of [OpenAI, *Vojta’s conjecture and strong Bombieri–Lang*, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The preprint result is an external hypothesis. Arbitrarily large **fixed** degree bounds are used.

## Statements

* **[Theorem 10](support.pdf#page=13).** Fix a number field $k$ and a dimension bound $g$. For each prescribed set of rational primes below the bad places, the number of $k$-isomorphism classes of semistable abelian varieties simple over $k$ is bounded in terms of $k,g$ alone. No polarization is included in the count. A separate case treats varieties with rationally simple adjoint Mumford–Tate group.
* **[Theorem 1 and Corollary 2](support.pdf#page=2).** Over the rationals this yields a uniform bound for weight-two newforms of trivial character and bounded coefficient degree at any squarefree level, counting individual Galois conjugates. For elliptic curves a [separate argument](../elliptic-conductors/) uses a rational-point inequality on seven factors and also studies general conductors.
* **[Theorem 3](support.pdf#page=2).** Over varying fields of bounded degree the count is geometric. It requires rationally simple adjoint, a common allowed set $S$ for ramification and bad reduction, and stable height with floor at least $\eta(1+\sum_{p\in S}\log p)$ for fixed $\eta>0$.

The product example on [page 13](support.pdf#page=13) shows unconditionally why exact support alone cannot give a uniform constant. A separate effective reduction for elliptic curves in §2 needs explicit exceptional equations and an additive constant.

## Proof guide

1. [The relative inequality](support.pdf#page=5) uses derivatives of the Hodge bundle in the fiber directions. The span can be smaller than the ambient cohomology. The proof identifies its flat orthogonal, then takes one determinant across all the factors at each derivative position. The power of the relative canonical bundle stays bounded as the number of factors grows.
2. [Selection and height comparison](support.pdf#page=8) use Ramsey’s theorem to obtain full-dimensional components of fibered powers. Each varying coordinate adds a positive amount to the height lower bound. The discriminant and reduced boundary together cost at most one normalized contribution per prime, even for a compositum.
3. [The integral group theorem](../ramification/ramification.pdf#page=10) gives a finite list of marked groups and geometric orders under $(V_0)$. In [§9](support.pdf#page=12), primitive idempotents in these orders separate the geometric simple factors by an isogeny of bounded exponent. [Vasiu’s compact factors theorem](https://arxiv.org/pdf/math/0408421v3#page=2) supplies the group condition when there is toric reduction. Semistability bounds the extensions needed to descend isomorphisms.
4. [The reduction to empty boundary](support.pdf#page=14) chooses full level after fixing the fibered power and a contact cutoff. Every divisor above the boundary, including exceptional divisors above crossings, has sufficiently large total contact. The degree can grow with the cutoff. The point sequence tends to infinity before the cutoff does.

## Checks

The [Lean file](Support.lean) proves the local weighted sum, a polynomial grid bound, a seven-factor inequality and stabilization of dimension increments from the stated inequalities. The [Python examples](verticalproduct.py) check 216 determinants and 324 lattices with rational projectors using exact arithmetic. They do not verify the geometry, height hypotheses or descent.

With the [pinned Lean dependencies](../../../notes/abelian-varieties/verification/) built, run from the repository root

```sh
python3 collection/iii/exact-support/verticalproduct.py
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/exact-support/replay.sh
```

The [replay](replay.sh) uses Lean 4.36.0 and `leanchecker`. Build the paper with `tectonic support.tex`.

**13 December 2026.** Danny Adkins directs the project. OpenAI Codex developed the arguments, prepared the paper and performed the proof checks.
