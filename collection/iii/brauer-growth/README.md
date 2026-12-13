# Torsion growth and Brauer groups of K3 surfaces

[Paper · 14 pages](growth.pdf) · [Source](growth.tex) · [Finite calculations](growth.py) · [Lean replay](replay.sh) · [Collection](../../)

Fix a projective K3 surface over a finitely generated field of characteristic zero. As the degree of an extension increases, more Brauer classes can become rational. How quickly can their number grow?

For every degree bound $D$, take the largest order of the Brauer group modulo constant classes over extensions of relative degree at most $D$. Write $V$ for the transcendental part of rational second cohomology, $E$ for its Hodge endomorphism field and $n=\dim_E V$.

| Endomorphisms | Order of growth | Example |
|---|---|---|
| Totally real | $D^{2/(n-1)}$ | $D^{1/10}$ in Picard rank one with $E=\mathbb Q$ |
| CM | $D^{2/n}(\log\log D)^{1/n}$ | $D^2\log\log D$ in Picard rank twenty |

[Theorem 10 and Corollary 11](growth.pdf#page=11) give matching bounds, up to constants depending on the surface and field. The orders persist on allowing **all forms** of the surface. They also apply to geometric invariants and to the quotient by algebraic Brauer classes. After one fixed extension, [Theorem 12](growth.pdf#page=13) gives asymptotic equivalents for base changes alone. The two arithmetic constants agree.

The K3 result uses the [adelic image theorem of Cadoret and Moonen](https://arxiv.org/pdf/1508.06426v1#page=2). Page 12 gives the cocharacter calculation needed in odd orthogonal dimension. [Orr and Skorobogatov, Theorem C](https://arxiv.org/pdf/1704.01647#page=3), establish boundedness for each fixed degree, including forms.

## Checking the proof

* **Subgroups, pp. 3–6.** The subgroup maximizing order divided by a power of field degree may have higher degree than the one it replaces. Maximizing the penalized quantity allows the use of entire isotypic summands. A Lie algebra bound controls deeper levels. A separate compactness argument handles the exceptional primes.
* **Combining the primes, pp. 6–9.** The cost of a choice is its logarithmic stabilizer index. At most one prime requires a fractional choice in an optimal vertex. Two split primes suffice to fill the remaining degree allowance with vanishing error for the asymptotic constant.
* **Arithmetic, pp. 11–14.** The signed permutation of determinant characters explains the CM factor. Descent uses restrictions to curves for a uniform cokernel bound, then invariant Kummer lifts for the sharper equivalent. This last step uses a rational point and trivial Picard action after a fixed enlargement.

For a general representation, check the product and bounded-index assumptions (1) and, for the finer asymptotics, the central cover in (2). The [application to arbitrary abelian varieties](growth.pdf#page=9) assumes rational Mumford–Tate for that variety. The specific CM family of Cadoret and Moonen uses classical results. In dimension $g\ge4$ the secondary factor in its maximal torsion exceeds every fixed power of $\log D$.

## Reproducing the checks

[Optimizer.lean](Optimizer.lean) proves the stabilizer counts and a finite lattice optimization lemma. [Envelope.lean](Envelope.lean) proves Lemma 2 as `Growth.Envelope.largest_maximizer`, including uniqueness and invariance under both the group and its commuting automorphisms. This uses finite groups, a finite abelian group with a distributive action, and a nonnegative real penalty. The arithmetic, algebraic groups, prime sums and geometric arguments are outside this formalization.

From the repository root, with the [pinned Lean project](../../../notes/abelian-varieties/verification/) built, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/brauer-growth/replay.sh
```

The script uses Lean 4.36.0, warnings as errors and kernel replay. The 13 axiom reports list only propositional extensionality, classical choice and quotient soundness.

In the paper directory, `python3 growth.py` checks CM critical subsets through dimension nine and signed trace maximization through five pairs. Build the PDF with `tectonic --untrusted growth.tex`. Danny Adkins directs the project. OpenAI Codex developed the arguments, manuscript and checks.
