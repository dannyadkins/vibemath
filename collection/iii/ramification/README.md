# Ramification and integral Mumford–Tate groups

**Series III · Uniformity in Arithmetic Geometry** &nbsp; [Collection](../../) · [Paper](ramification.pdf) · [LaTeX](ramification.tex) · [Lean replay](replay.sh)

A marked abelian variety determines a point of a moduli space. At a prime where the point field ramifies, inertia may permute its conjugates even if every variety has good reduction. Looking at the whole orbit makes this permutation visible. It can force a uniform piece of the Galois image at an entirely different, prescribed set of primes.

## Which conclusion needs which hypothesis?

* **[Theorem 1](ramification.pdf#page=1).** Fix dimension, field degree bound, fine level, a positive constant $\eta$ and a finite nonempty set $P$ of coefficient primes. For principally polarized varieties of sufficiently large stable height, assume the log root discriminant of the **marked point field** plus the normalized radical of toric reduction is at least $\eta$ times the height $H$ of §1. One nontrivial connected semisimple normal factor of the Mumford–Tate group, in one of finitely many integral positions, then contributes a uniform principal subgroup at each prime in $P$ to the closed adelic commutator. These subgroups occur with identity outside the prescribed coordinates. This uses no Diophantine conjecture. The depth may depend on $P$.
* **[Theorem 2](ramification.pdf#page=2).** Assume the bounded-degree, empty-divisor case of Vojta’s inequality $(V_0)$ in §1, as in [OpenAI, Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf). The full Mumford–Tate groups in bounded degree and dimension occupy finitely many integral symplectic positions for principal polarizations. This includes the center. There is no height restriction.
* **[Corollary 8](ramification.pdf#page=12).** Under the same $(V_0)$, arbitrary polarizations give a finite list up to integral linear conjugacy. The argument bounds the trace discriminants of ground-field endomorphism rings. This supplies [hypothesis (D) in the surface paper](../../../notes/abelian-varieties/surfaces/surfaces.pdf#page=1). That paper uses further arguments for the adelic index. The [Coleman paper](../../../notes/abelian-varieties/) obtains the discriminant bound under weak Bombieri–Lang over number fields.

## Proof guide

1. **Short cycles, §3.** If only a vanishing fraction of sheets lie on short cycles around a boundary component, sections on the covers bound the height of all such contacts. The order of limits matters when the cover varies.
2. **Labels, Sections 4–6.** The fixed part theorem and uniqueness in the symmetric domain detect a permutation on the varying monodromy. Positive measure then gives an open set of conjugators. A single rational monodromy matrix works throughout $P$.
3. **Actual images, §2 and the end of §6.** A Lie algebra in a limiting image does not by itself give containment for nearby fibers. In the normalizer a characteristic polynomial kills the complementary projection exactly. A second argument separates the desired prime from the other adelic coordinates.
4. **Integral positions, Sections 7–8.** Under $(V_0)$, [Brunebarbe’s Theorem 1.6](https://arxiv.org/pdf/1606.03972v1#page=3) forces sufficient point-field discriminant at high level. Fixing the detected coordinates at a special point lowers the derived dimension. Finiteness of double cosets in a fiber product keeps the first factor in position. On a Zarhin product the integral lattice of the original variety is a module over a fixed order. Averaging gives the bound for the trace form after descent.

## Checks

[Orbit.lean](Orbit.lean) checks the change of label, the kernel action under a transitivity input, the incoming-point implication under a uniqueness input and a local inequality. [Margin.lean](Margin.lean) checks polynomial annihilation of a complementary projection. The seven axiom reports concern these deductions. The analytic group, height and Hodge arguments are written proofs.

With dependencies built in the [pinned Lean project](../../../notes/abelian-varieties/verification/), run from the repository root

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/ramification/replay.sh
```

The paper builds with `tectonic ramification.tex`. Danny Adkins directs the project. OpenAI Codex developed the arguments and prepared this edition.

**13 December 2026.** The orbit argument, fixed-prime normalizer test and induction on complementary domains appear together here. The two theorems have different hypotheses.
