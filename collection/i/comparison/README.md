# Comparison at a fixed Hodge fiber

**Series I · The Arithmetic of Hodge Classes** &nbsp; [Collection](../../) · [Proof map](companions/guide.pdf) · [Source](companions/guide.tex) · [External texts and hashes](companions/external.tsv)

A smooth projective variety has a rational cohomology space over the complex numbers. It also has a space of arithmetic classes at each prime. Identifying a subspace after extending scalars to a local field can lose track of the individual rational vectors. The two questions here are whether a Hodge class has the same conjugate in these descriptions and how much of its symmetry group survives reduction modulo prime powers.

**Both papers are conditional on the indicated parts of the OpenAI December preprints.** Several inputs are constructions inside proofs. The final statements of those preprints alone do not provide the data used here. The [proof map](companions/guide.pdf) gives the dependencies by section and by line in the sources.

## One adelic tensor for conjugate Hodge comparisons

[Paper](comparison.pdf) · [LaTeX](comparison.tex) · [The identification of the conjugate](comparison.pdf#page=12)

For a smooth projective variety over $\overline{\mathbb Q}$ and a rational Hodge class $v$ of degree $2p$ twisted by $p$, Theorem 1 identifies a rational Hodge class on each conjugate variety. Its dyadic realization is the transported class and its de Rham coordinates are the conjugates of the original coordinates. The last section gives the extension to complex points, descent of marked Hodge loci of bounded polarization norm, and the connected dyadic Mumford–Tate comparison over finitely generated fields, under its additional hypotheses. For abelian varieties see [Deligne’s absolute Hodge theorem, 2.11](https://www.jmilne.org/math/Documents/Deligne82_1982.pdf). No algebraic cycle representing a Hodge class is constructed here.

* **Analytic step.** Sections 2–3 use Theorem A.1 of [*Adelic comparison for tensors and Hodge filtrations*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) (A). The concentration estimate is made over the entire field before restriction to a specified set of embeddings. Corollary 4 requires a bound on weighted offsets independent of block size at fixed scale and replica number.
* **Simultaneous choice.** In the two-packet comparison, a prescribed exponent interval is allowed. For the exponents of Z §12.8, $S=k^\beta$ and $2\beta>1+\alpha$ uniformly. At fixed positive tolerance the failure estimate tends to zero after taking the block limit first. The later selection needs arbitrarily large successful dyadic replica counts, with no independence between counts.
* **Geometric step.** Theorem 1 uses the unit anchor, measuring rules, grids and local preparations from [*Effective Zilber–Pink for mixed Shimura varieties*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf) (Z), Sections 10–13 and Theorems 15.3 and 15.5 as specified in §1, together with A §B10. Section 4 constructs the common arithmetic tensor before making local choices. This order lets both embeddings use the same coefficients. Two separate uses of Z Theorem 11.4 would leave the relation between the targets open.
* **Families.** Section 7 lists the extra inputs on returns and markings, including Z §7.5, Theorem 11.4, Corollary 14.3, §14.3 and Proposition 15.1. The proof needs algebraic points on the chosen sheet of the marked locus. At a complex fiber the [transport argument](comparison.pdf#page=15) conjugates an algebraic horizontal section and its finite étale counterparts. If cohomology has torsion, reducing at a single level can give extra classes. Reduction from a higher level followed by multiplication by a power of the prime in [the proof](comparison.tex#L1032-L1066) isolates the free lattice, using [SGA 4 XVI, 4.1 and 5.1](https://www.normalesup.org/~forgogozo/SGA4/16/16.pdf#page=13).

## Mixed moduli at a fixed Hodge fiber

[Paper](mixed.pdf) · [LaTeX](mixed.tex) · [Hypotheses](mixed.pdf#page=2) · [Integral applications](mixed.pdf#page=20)

Fix a finite sum of twists of top cohomologies of smooth affine varieties over a number field, or a compatible geometric subquotient as in §1. Theorem 1 gives one finite extension over which the Zariski closure of the Galois image at every prime equals the Mumford–Tate group over that local field. Section 7 specifies the extra hypotheses for finitely generated fields.

| Conclusion | Inputs and limits |
|---|---|
| Connected comparison at all primes | The fixed-prime test needs A Sections A–H, the binary and point constructions of Z Sections 6, 10–12 and 15, the proofs in [*Monodromy and algebraic relations among periods*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) Sections 10–13 specified in §1, finite restriction below and the analytic step of the first paper. |
| Integral equations and tensor invariants | Fix the polynomial degree and subgroup index bound first. At all sufficiently large primes the evaluation span equals the saturated lattice. This controls every power of those primes. The growing-prime argument needs the radius theorem below only at the first level. Absolute semisimplicity is asserted for residual representations in the pure polarizable case. |
| Bounded local index at all primes and maximality on the simply connected cover at sufficiently large primes | Section 8 uses finite group and CM results, including [Cadoret and Moonen, Theorem A(i)](https://arxiv.org/abs/1508.06426) on an auxiliary CM variety. The bounds are for one fixed system. Bounded local indices alone do not imply an open image in the adelic product. |
| One rational Hodge conjugate at every prime | [Corollary 3](mixed.pdf#page=18) uses the fixed-prime tests and the first paper’s conjugation and de Rham inputs, with the marked-locus hypotheses for complex fibers. The transport extends to rational subquotients and Hodge morphisms. The integral statement concerns cohomology modulo torsion and the lattices induced by the chosen presentation. |
| One rational group including components | [The arithmetic argument](mixed.pdf#page=20) also requires compatible simultaneous geometric descent and connected comparison for the system with the Tate line. The connectedness field uses the kernel **after projection**. The example of a quadratic twist shows why. For Nori objects see [§4 of the proof map](companions/guide.pdf#page=3). |

The two finite tests in §2 have different jobs. A lower bound on evaluation spans uses density at two before any containment at the odd prime. For containment, an image column that agrees at two and differs at the odd prime would give an impossible map between the two parts of a single cyclic group. This separates the two directions of the comparison.

**Why the prime restriction matters.** Take the first cohomology of a non-CM elliptic curve over a number field containing its 3-torsion. One can remove the origin to obtain a smooth affine presentation. At 3 the Galois image reduces to the identity, even over any further finite extension. The image in the adjoint group thus misses the class of a nontrivial elementary matrix modulo 3. Its inverse image in the simply connected group cannot be all of $\mathrm{SL}_2(\mathbb Z_3)$. This is compatible with both Zariski density and finite local index.

### Supporting proofs

* [Finite lattice quotients of binary Hodge measurements](companions/finite-bands.pdf) · [LaTeX](companions/finite-bands.tex). Theorem 1 constructs restriction to arbitrary integral moduli from the binary inputs in A and Z. The signed surface energy requires its own comparison in §7.
* [A radius bound for geometric frame covers at a degeneration](companions/radius.pdf) · [LaTeX](companions/radius.tex). Theorem 4 is for fixed geometric families over curves. The proof uses classical ramification, semistable comparison and uniform local constancy. At exceptional places the proof uses [Ito, Theorem 1.4 and §6](https://arxiv.org/pdf/2008.07794v2#page=4). It checks descent of the marking after an annulus coordinate change. A bound for the covering degree alone would not recover the prescribed marking.

## Reproduction and scope

Each LaTeX file compiles separately with Tectonic. The [register](companions/external.tsv) identifies the versions used. The $p$-adic Schanuel reference records a method only.

The eight Lean files have 31 axiom reports. [Fourier](kernel/Fourier.lean) proves the finite character calculation. [Marking](kernel/Marking.lean) deduces persistence given a displacement witness and a subgroup test. [PadicDigits](kernel/PadicDigits.lean) deduces rationality from short relations at every sufficiently large scale. [Baker](kernel/Baker.lean) and [Crossing](kernel/Crossing.lean) check the change of digits and numerical distance inequalities. [Mixed](kernel/Mixed.lean) checks restriction, a kernel, a Bézout identity and an inequality given the size bounds. [Slope](kernel/Slope.lean) starts with numerical relations from the geometry. The comparison theorems, analytic estimates and geometric inputs are written arguments.

### One sample sequence for two embeddings

[Selection](kernel/Selection.lean) checks the selection step in [Conjugate Hodge comparisons, §4](comparison.pdf#page=9) and [Mixed moduli, §5](mixed.pdf#page=14). At a given block length, one random sample specifies the places, thermal data and phases. Its $i$-th bit records **joint** success of all prescribed tests at replica count $2^i$. The theorem requires a fixed positive lower bound on the success probability for each index eventually along the block ultrafilter. The sets of block lengths may depend on the index. It also requires the probability of failure of each additional admissibility test to tend to zero.

`SimultaneousSelection.block_selection` constructs a single sequence of samples. Each admissibility test holds eventually. For unboundedly many indices, the joint test at that index holds eventually. The proof uses compactness of probability measures on binary sequences and countably many finite intersections. It assumes no independence. Success can alternate between even and odd indices. An unbounded set suffices because local realization is available at every sufficiently large dyadic count.

The Lean proof treats the ordinary probability argument. Measurability of the geometric tests, the uniform estimates, saturation to assemble the list of tests, transfer to the enlargement and the local realization theorems remain outside it.

Use the [pinned Lean project](../../../notes/abelian-varieties/verification/) with dependencies built. From the repository root run the [replay](kernel/replay.sh) with Lean 4.36.0 and `leanchecker`.

```sh
cd notes/abelian-varieties/verification
lake build Mathlib.MeasureTheory.Measure.Prokhorov Mathlib.MeasureTheory.Measure.Portmanteau
lake env bash ../../../collection/i/comparison/kernel/replay.sh
```

**14 December 2026.** Danny Adkins directs the project. OpenAI Codex developed the arguments, prepared the papers and performed the proof checks, including a second reading. The citation lists identify precursor project manuscripts for attribution. The necessary arguments from them appear here. The checks cover the indicated deductions and do not certify the imported preprints or constitute independent human review.
