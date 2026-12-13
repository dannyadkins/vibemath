# Formal scope of the specialization argument

[Paper and proof guide](../README.md) · [Final group theorem](Adelic.lean) · [Replay](replay.sh)

The endpoint is `SmallPoints.fullImage`. Its conclusion is $H=\top$ in an ambient topological group. To apply it, take the arithmetic image as the ambient group, the specialized image as $H$, the component kernel as $F$ and the quotient by its closed commutator as $\pi$. The paper supplies the following arithmetic and geometric facts by written proofs.

| Lean input | Mathematical obligation |
|---|---|
| [Blocks](Adelic.lean) | Finite projections detect the topology on the kernel. The exceptional block and primes beyond the cutoff have the indicated full projections from the intersection of $H$ with the kernel. Distinct good factors are separated from the other blocks and perfect. |
| [Level](LocalLift.lean) | The moving level detects $F$, the maps commute with reduction, the residual derived group has the required generators and perfectness, and residual surjectivity lifts to the specified depth. |
| [Estimate](Balance.lean) | One nonzero determinant has the product formula and the displayed archimedean, vertical and paired bounds. The height, error and pair-count conditions must hold for that determinant. |
| [Two evaluations](Frobenius.lean) | Double transitivity, the size condition on the constant quotient, its abelian kernel image, the arithmetic section and decomposition, the conjugation action and the two compatible specializations of a Frobenius lift. |

[TraceBound](TraceBound.lean) proves a regular-representation trace identity and the iterated denominator bound under valuation and derivation hypotheses. [Clusters](Clusters.lean) proves simultaneous jet divisibility for local polynomial rows using [Jets](Jets.lean) and [Pairs](Pairs.lean). Their passage to the determinant estimate over the global cover remains on paper. [Bounded](Bounded.lean) and [LocalLift](LocalLift.lean) pass from the finite inequality to the moving-prime conclusion. [Independence](Independence.lean) assembles any finite family. [SmallPoints](SmallPoints.lean) and [Universal](Universal.lean) address the permutation and constant-field steps.

Run from the repository root with the [pinned dependencies](../../../../notes/abelian-varieties/verification/) built.

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iii/adelic-pisot/lean/replay.sh
```

The script uses Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, warnings as errors and `leanchecker -v`. The twelve modules have thirty printed axiom reports. The replay checks the stated implications, including the input structures printed in the final module. It does not construct the abelian scheme, normalized cover, arithmetic height bound or Frobenius data in Lean.
