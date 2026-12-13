# Editions and credits

[Hodge Classes, Periods, and Arithmetic](README.md) · [Ten results and their hypotheses](status.md)

## 14 December 2026

**[A lower bound for Uniform Hodge Zilber–Pink](i/uniform-hodge/uniform.pdf#page=13).** Two Kummer extensions on a line show that no polynomial in the flag-orbit dimension of the constant can bound any of the three degree sums. The [unit equation calculation](i/uniform-hodge/#why-the-constant-matters) is unconditional. The optimal number of copies for the common section argument is a separate statement. The general upper bound retains hypotheses (G) and (U).

**[Conjugation on complex fibers](i/comparison/).** Section 7 of the first paper now constructs the free lattice at finite levels even at primes dividing the torsion order. [Corollary 3 of the second](i/comparison/mixed.pdf#page=18) specifies the common rational conjugate for rational Hodge subquotients and morphisms. Under the additional arithmetic hypotheses the kernel defining the connectedness field is taken after forgetting the Tate line. [A quadratic twist](i/comparison/mixed.pdf#page=20) shows how two components can merge. The fixed-prime and marked-locus inputs remain external.

**[Proofs of period identities](ii/period-decision/decision.pdf#page=10).** Under the point hypotheses of §6 in setting R, a single finite theory suffices for a search that produces proofs of true identities conditional on validity of the integral codes. With the exact tangent image and the algebraic calculus, it also certifies a reduced Gröbner basis for the full ideal of relations. The [named-periods paper](ii/named-periods/definitions.pdf#page=2) now obtains (Eq) from the point gap assertion and explains how to certify validity of each retained name. Uniform bounds for a whole format still use families. [Remark 6](ii/period-decision/decision.pdf#page=11) has moved to page 11.

**[Two volume arguments](ii/volumes/).** The previous appendix obtained the finite list of last Lie spaces needed for counting. [Proposition 15](ii/volumes/volumes.pdf#page=16) now establishes the full finiteness statement (F) on each fixed level cover from the comparison inputs in setting U. The new rank calculation also controls the first Lie grade. For irrationality alone, [§8](ii/volumes/volumes.pdf#page=12) requires only the weight $-4$ part of (G) for one joint pair of twelfth roots with its Tate line. The bounded-interval and uniform field bounds still use (P) and (F).

**Eisenstein attribution and deformation argument.** The earlier edition omitted [Benjamin Severn’s Theorems A and B](https://hexagonmath.org/pdf/2610.00387v2#page=2) and [the paper by cm_symmetry_scout and lelong_ridge](https://rstation.ai/problems/hodge_conjecture/papers/56), both from October. They overlap the main statements of [the Eisenstein paper](iv/eisenstein/). The revised paper credits those results and [Severn’s Theorem 11.2 on powers](https://hexagonmath.org/pdf/2610.00387v2#page=25). Sections 11–12 explain why partial exchange fixes deformed squares and why the four divided equations define the strict transform. The statements are unchanged.

**Scope of the summaries.** The [reader’s guide](guide.md) now spells out the rank and degree bounds in Uniform Hodge Zilber–Pink and separates the two decision problems for the real exponential field. The [contents](README.md#iii-uniformity-in-arithmetic-geometry) distinguish the degree of a lifted point on a curve at finitely many primes from the all-prime equality on the rational line.

**Two guide corrections.** The [named-periods guide](ii/named-periods/) overstated Lemma 4. The logarithms must be linearly independent over $\mathbb Q$ modulo the $S$-unit logarithm space. For a rational prime $p$ below no place in $S$, the real logarithms of $p$ and $p^2$ both lie outside this space, yet $\log(p^2)=2\log p$. The [integration guide](ii/integration/) in [12148fa](https://github.com/dannyadkins/vibemath/tree/12148fadda0de647e501b3b18d4128c00e9e6176/collection/ii/integration) pointed to [Remark 6 on page 10 of that edition](https://github.com/dannyadkins/vibemath/blob/12148fadda0de647e501b3b18d4128c00e9e6176/collection/ii/period-decision/decision.pdf#page=10) for the existence of bounds under U for each fixed format. The manuscripts are unchanged.

**[Deciding relations among periods](ii/period-decision/).** A fixed-frame dimension argument in Lemma 5 now uses the exact tangent image of Theorem 7.6(ii) directly. The pinned preprint uses part (i) to prove part (ii). Section 6 gives a pointwise route to the algorithms under the same model-uniform requirement. The stronger bounds for varying coefficients retain the family argument.

**Three proof details.** The [Eisenstein construction](iv/eisenstein/) now explains how derived existence gives a bounded perfect complex. The [exponential paper](ii/exponentials/) specifies the Tate twist for paths and the projection to effective coordinates before polynomial continuation. [Mixed moduli, §3](i/comparison/mixed.pdf) identifies the translated lower word as the uniform variable in the carry calculation. The theorem statements are unchanged.

**Stronger [Corollary 2 on Hodge loci](i/uniform-hodge/uniform.pdf#page=2).** One list now gives a uniform total-degree bound for maximal special subvarieties selected by either sign of the period-defect difference. Lemma 7 replaces the marked-component induction with a rank-stratum argument. The [Lean proof](i/uniform-hodge/Defects.lean) checks the final order argument assuming the geometric inequalities. Additional closed exceptional sets carry their own degree cost. The comparison hypotheses are unchanged.

[Simultaneous selection in Lean](i/comparison/kernel/Selection.lean) checks how one sample sequence can satisfy countably many admissibility conditions and retain unboundedly many successful replica counts. The proof constructs the limiting law. The [guide](i/comparison/#one-sample-sequence-for-two-embeddings) lists the analytic inputs that remain outside Lean.

**Bounded volume range.** The paragraph after [Theorem 1 in the volume paper](ii/volumes/volumes.pdf#page=2) now repeats the bounded-interval condition for subsets of the spectrum. Cyclic covers show why this condition is essential. The theorem already imposed the volume bound.

**Comparison parameters.** [Conjugate Hodge comparisons](i/comparison/comparison.pdf) now treats any prescribed admissible exponent interval in the simultaneous selection argument. The earlier numerical choice sufficed for the two applications. [Mixed moduli](i/comparison/mixed.pdf) distinguishes binary labels from branch indices and states the geometric presentation requirement at the start of the marked descent argument.

[The radius estimate, Theorem 4](i/comparison/companions/radius.pdf#page=6), now spells out the descent at exceptional places. The annulus cover supplied by Ito can use different coordinates. A further root in the covering coordinate trivializes the inertia model and the marking descends on every component of the fiber square.

**Scope of [Mixed moduli, Theorem 1(3)](i/comparison/mixed.pdf#page=2).** The abstract and the last sentence of (3) now repeat the large-prime restriction for maximality on the simply connected cover. The proof in §8 used this restriction throughout. The conditional Zariski-closure equality in (1) remains an all-prime statement.

**Correction to the [Uniform Hodge Zilber–Pink guide](i/uniform-hodge/).** The [initial summary](https://github.com/dannyadkins/vibemath/blob/7dca670a6ab5cd2c3a292711bb791eeb925948e1/collection/i/uniform-hodge/README.md#L17) omitted the strict transform of the special curve. The Hodge locus in the example has two components, as stated on [page 9 of that edition](https://github.com/dannyadkins/vibemath/blob/7dca670a6ab5cd2c3a292711bb791eeb925948e1/collection/i/uniform-hodge/uniform.pdf#page=9). The paper and its density criterion are unchanged.

[Uniform Hodge Zilber–Pink](i/uniform-hodge/) gives conditional degree bounds for both defects. A contracted divisor shows why equality of period defects needs a maximal-rank qualification in the density criterion. Theorem 20 gives a qualitative equivalence independently of the arithmetic comparison input. Theorem 22 uses an additional model-uniform hypothesis.

**Correction to [Integral tropical Hodge classes, §10](iv/integral-tropical/integral.pdf#page=21).** The finite test for hard Lefschetz now checks the dimensions of each source and target before taking determinants. Poincaré duality gives equality in complementary total degrees. An individual bidegree map can be rectangular. The [example and regression check](iv/integral-tropical/#a-dimension-check-before-determinants) cover the shear on an affine two-torus. The statements of the cycle theorems are unchanged.

[Integral tropical Hodge classes](iv/integral-tropical/) gives the signed integral theorem on translation tori, saturation on the specified compact manifolds and split embeddings in graph Jacobians. Corollary 4 treats a common rational scale independently of hard Lefschetz. The general projective application and numerical pairings specify separate cup-product and definiteness inputs.

[Specialization on arithmetic curves](iii/specialization/) treats arbitrary fixed families, including those with constant factors. The paper gives the isogeny graph and simultaneous Frobenius arguments in full. A Lean proof checks the compact lifting step at the inverse image of the simply connected residual group.

[Defining periods in the real exponential field](ii/named-periods/) gives a conditional decision theorem for named periods and a separate definability algorithm under a joint orbit hypothesis. Section 4 bounds a field giving connected image using the discriminant. The [volume paper](ii/volumes/) now links to the SLMath copy of Thurston’s notes.

[Hyperbolic volume multiplicities and the dilogarithm](ii/volumes/) gives conditional answers to both volume questions of Gromov. The appendix proves the required finite list from the stated setting U comparison inputs. The regulator theorem uses a separate group comparison.

[Detecting small Galois images by Frobenius](iii/frobenius/) adds the simultaneous group bound under the full symplectic similitude hypothesis. Corollary 14 states the common-set extension in Pink’s numerical range. The Lean checks include the second-moment deduction for one conjugate at both auxiliary primes.

[Sparse exceptions to uniform Galois orders](iii/sparse-orders/) proves the counting results for torsion maps, including a single exceptional set across degree bounds. The proof specifies the fixed polarization and the rational normalizer argument in Lemma 15. Lean checks the common deletion step from the separate counts.

[Abelian quotients in semisimple adelic groups](iii/commutators/) determines the local commutator-index ratio at every prime, including two and three. This yields the leading constant with no unspecified local factors. The same subgroups give the sharp commutator level. The finite checks include all subgroups modulo 8 and 9.

[Weil classes for the Eisenstein field](iv/eisenstein/) gives the construction on split eightfolds and the consequence for sixfolds of arbitrary discriminant. Sections 10 and 11 detail the normalization on all cohomology and the test over two dual numbers. Lean checks the linear argument for the number of equations given its geometric inputs. The additional assumptions for powers and Tate classes appear in Section 13.

## 13 December 2026

[Two reductions and the integral cycle map](iv/two-reductions/) computes exact defects on a tower of covers, combines two constructions of the parity obstruction and treats independently labeled factors. The earlier lower bound uses different equations.

[The first exceptional Hodge class](i/exceptional/) gives the leading constant for the maximum finite first power and first exceptional codimension. The examples include exact first powers, a separate family for the asymptotic estimate, and a cohomological cycle criterion.

[Paths to conjugate points](ii/conjugate-paths/) pairs a specialization theorem with a quintic example. The exact arithmetic tests include a resultant calculation. Lean proves a square-class test from the prescribed valuation pattern.

[The shuffle paper](ii/shuffle/) now proves the full formal ideal in Corollary 5. The added argument uses a common relative boundary and subdivision of the product simplex. The numerical results still require the joint orbit hypothesis.

[Subexponential Shafarevich bounds](iii/shafarevich/) treats arbitrary subsets of a prescribed set of places. Its Lean theorem proves the deletion argument from the high-point counts and support bound.

[Uniform multiplicity for a prescribed set of bad primes](iii/exact-support/) treats simplicity over the ground field and includes the squarefree modular consequence. Section 10 gives a reduction from the truncated inequality to its empty-divisor case for the qualitative results.

[Ramification and integral Mumford–Tate groups](iii/ramification/) gives the prescribed-prime result and a conditional finiteness theorem. Corollary 8 gives a second route to the trace-discriminant bound in the surface paper.

[Comparison at a fixed Hodge fiber](i/comparison/) brings together two conditional papers on conjugation and Mumford–Tate groups, with the supporting proofs of finite restriction, signed energy and marked radius bounds. The guide distinguishes the external inputs for each assertion and lists the seven Lean modules.

[Exponentials over the field of periods](ii/exponentials/) now credits the overlapping results of [Long and Le Blanc, §8](https://hexagonmath.org/pdf/2612.01535v1#page=18). The paper and guide distinguish the comparison assumptions. The statements and proofs are unchanged.

[Short relations among vanishing cycles of nodal hypersurfaces](i/nodes/) treats the minimum support, equality for the total number of nodes and the unique family of largest dimension in one paper. The last sections include a qualitative lifting proof and an étale argument for general singular loci.

[Sharp multiplicity bounds for elliptic conductors](iii/elliptic-conductors/) uses a rational-point case of truncated Vojta. The paper includes a seven-factor reduction for squarefree conductors, sharpness examples and a formal proof of the finite weighted count from the stated height inputs.

[Bit complexity of integration and exact tests for periods](ii/integration/) separates the fixed-format approximation algorithm from the conditional exact tests. The opening summaries of the Chow retraction now specify dimension $n\ge2$, as in the paper.

Added a [reader’s guide](guide.md) and links to the effective supplement and the surface theorem under (D). The two Pisot papers now cite Dèbes and Zannier’s universal Hilbert sequence over the rationals. The statements and proofs are unchanged.

[Deciding equality and algebraic relations of Kontsevich–Zagier periods](ii/period-decision/) states its model-uniform comparison input in §2. A second use of submersion at a larger scale identifies the full numerical locus. This paper treats arbitrary integral presentations and is separate from the earlier 1-period algorithm.

[Torsion growth and Brauer groups of K3 surfaces](iii/brauer-growth/) gives two-sided growth estimates including forms, asymptotic equivalents after fixed enlargement for base changes, and a secondary term for a CM family. The Lean files prove the finite optimization lemma.

[Simply connected varieties and algebraic correspondences](iv/simply-connected/) proves a retraction of rational Chow motives and gives same-dimension reductions for the rational Hodge and Lefschetz standard conjectures. The description of integral descent now makes the coefficient field explicit.

[Exponentials over the field of periods](ii/exponentials/) gives a conditional transcendence theorem and relative differential-rank formula. The one-endpoint proof and its Lean deduction are distinguished from the general argument. Two section references in the adelic Pisot guide have been corrected.

[Fields of definition and computation of Betti strata](i/betti/) gives a pointwise monodromy formula and proves descent under the hypotheses of Gao and Zhang’s Conjecture 7.1. The example for Question 7.2 remains in its separate two-page note.

[Pisot units with full adelic image](iii/adelic-pisot/) treats all primes simultaneously for each fixed abelian scheme. It uses a new sequence and a different height estimate. The earlier fixed-prime paper is unchanged.

[A shuffle theorem for elliptic and higher genus integrals](ii/shuffle/) separates formal period independence from numerical independence under the joint orbit hypothesis. The repeated-endpoint construction uses the marked complex of Deligne and Goncharov.

[Integral cycle descent on ninefolds](iv/ninefold/) constructs unbounded integral defects eliminated by a connected étale double cover. The single auxiliary fivefold replaces two auxiliary varieties in earlier versions.

[Torsion outside the first Betti stratum](iv/betti-torsion/) gives a rational-base example in all codimensions and a local lower bound for exact orders. The introductory text now specifies $d\ge2$ in the Pisot construction and follows the original Coleman paper in stating weak Bombieri–Lang over number fields. Neither theorem statement changed.

[Hilbert irreducibility along a sequence of Pisot units](iii/pisot/) is the first new paper in the collection. Its two results concern finite covers and the full joint image at any fixed finite set of primes. The [proof guide](iii/pisot/README.md#checking-the-proof) describes the external results and exact checks.

The collection also links to the [earlier papers and supplement](../notes/abelian-varieties/). Their original numbering, hypotheses, sources and verification records are preserved.

Danny Adkins directs the project. OpenAI Codex contributed mathematical arguments, manuscript preparation, software and proof checks. Each paper's guide specifies the scope of the computations and any Lean verification. These checks do not constitute independent peer review.
