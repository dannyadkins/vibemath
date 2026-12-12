# Proofs and reproducibility

[Manuscripts](../README.md) · [Proof checks](../CHECKS.md) · [Geometric inputs](GEOMETRY.md) · [Intermediate statements](frey_mazur/formal/SCOPE.md)

## What Lean proves

* **Endomorphism rings.** [Chow.coleman](frey_mazur/formal/Chow.lean#L47-L51) gives finitely many isomorphism classes of integral rings for both ground-field and geometric endomorphisms. Its arguments include [FixedCount](frey_mazur/formal/Charts.lean#L10-L18) and [Chow.Inputs](frey_mazur/formal/Chow.lean#L32-L38) at the dimension bound $g$.
* **Tate and generalized Frey–Mazur.** [Chow.tate](frey_mazur/formal/Chow.lean#L53-L57) gives one positive integer $D$ for every pair and every positive level. It uses `FixedCount` and `Chow.Inputs` at $3g$. [TateAt](frey_mazur/formal/Transfer.lean#L849-L854) gives the kernel, lifting and existence statements. [SchemeTateAt](frey_mazur/formal/Descent.lean#L561-L564) adds finite surjectivity of **every** lift of $Df$ when $f$ is bijective and $n\nmid D$.
* **Simultaneous interpolation.** [Projection.lean](interpolation/Projection.lean) proves the common projection and block identities and combines them in `Interpolation.interpolate`. The inputs include trace duality for the orders, integrality on the quotient lattices and the action of the orders on torsion as described in [Paper I, §7](../coleman/coleman.pdf#page=8). The construction of these data is outside Lean.
* **The Galois algebra.** [Span.lean](interpolation/Span.lean) proves the finite index bound of [Paper I, §8](../coleman/coleman.pdf#page=9) from the orbit quotient and a map back with commuting matrix entries. The existence and bounded degree of the isogeny and the passage to the full Tate module are paper arguments.
* **Algebraicity.** [Chow.algebraic](frey_mazur/formal/Chow.lean#L14-L24) realizes a complex linear map carrying periods to periods by a geometric homomorphism. The proof bounds the dimension of the Zariski closure of its torsion graph by [a polynomial dependence argument](GEOMETRY.md#5-a-criterion-using-the-graph-on-torsion-points).
* **Descent of polarizations.** [Rigidity.lean](descent/Rigidity.lean) shows that a finite-order action on an integral lattice which is scalar modulo $m>2$ and fixes a nonzero vector is trivial. [The application to the Hom lattice](GEOMETRY.md#2-descent-of-an-arbitrary-principal-form) uses geometric duality.
* **Periods.** [Stop.lean](decision/Stop.lean) checks abstract dimension inequalities, the propagation and lifting of congruence layers, and related group identities. [PeriodIdeal.lean](decision/PeriodIdeal.lean) proves termination and equality with the evaluation kernel for a Noetherian ring under explicit hypotheses. [Elimination.lean](decision/Elimination.lean) identifies the relations among rational expressions by localization and contraction. The theorem `first_independent` combines the stopping result with a criterion for algebraic independence after the denominator tests. The arithmetic and geometric bounds, the enumeration procedure and the finite algorithms for testing ideals and computing Gröbner bases remain outside Lean.
* **Surfaces.** [Specialization.lean](kisin/Specialization.lean) checks the valuation bounds and algebraic contradiction under explicit assumptions. [Contraction.lean](kisin/Contraction.lean) verifies the seven coordinate blocks and the centralizer implication. [Filtered.lean](kisin/Filtered.lean) gives a second proof of the contradiction directly on a filtered algebra. [Weights.lean](kisin/Weights.lean) and [Cycle.lean](kisin/Cycle.lean) connect the valuation on a finite Frobenius cycle to the matrix filtration. [Surface.exclusion](kisin/Surface.lean) combines these proofs with the four-dimensional trace and the sixteen matrix-unit pairs. The initial Frobenius equations, the polynomial identities of the specialized projector and the global adelic argument still require the paper.
* **Odd symmetric powers.** [Symmetric.lean](kisin/Symmetric.lean) proves the trace obstruction for a binary filtration, along with the unit-system, scalar pairing and valuation lemmas. In dimension four [Cube.exclusion](kisin/Cube.lean#L134-L142) uses the Frobenius equations and a [description of the reduced image](kisin/Cube.lean#L90-L98) in an eigenbasis. It proves irreducibility and the absence of nonzero square-zero elements directly. [Theorem 8](../surfaces/surfaces.pdf#page=13) supplies the integral eigenbasis argument and treats higher dimensions on paper.

The main proof in Paper I assumes weak Bombieri–Lang. Lean starts from a [qualitative bound for fixed charts](GEOMETRY.md#4-the-point-bound-for-fixed-charts). It also derives that bound from the quantitative assumption of Appendix A, giving [the second route](frey_mazur/formal/Siegel.lean#L136-L150). The geometric inputs in `Chow.Inputs` consist of the [Riemann forms with a common Galois action on pairing values](frey_mazur/formal/Criterion.lean#L15-L23) and [high-level moduli charts](frey_mazur/formal/Siegel.lean#L83-L89) with the specified general-type property. [This note](GEOMETRY.md) explains their mathematical interpretation. They occur as theorem arguments. A dependency report listing only standard axioms cannot discharge such arguments.

## Repeat the checks

Work in this directory. The integrity check uses only the Python standard library. Run with assertions enabled.

```sh
python3 -B verify.py
```

This checks the [manifest](../SHA256SUMS), local links, citation keys, cross-references, dependency reports and recorded replay markers. To compare the statement definitions with the original archive, add `--original /absolute/path/to/UniformBombieriLang.lean`. The local file narrows imports and removes the final unproved assertion. Its definitions are preserved.

The computations below use Python 3.11 with NumPy, Tectonic and Poppler. The finite programs are independent of Lean. The PDF check compiles into a temporary directory, rejects warnings and compares the extracted text page by page, preserving layout. PDF creation dates can differ.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install numpy==2.4.6
.venv/bin/python -B run.py tests
python3 -B run.py papers
```

With Elan and Lake, the [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Fetch the project imports before running the proofs.

```sh
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' frey_mazur/*.lean frey_mazur/formal/*.lean descent/*.lean decision/*.lean kisin/*.lean interpolation/*.lean | sort -u)
lake env python3 -B run.py companions
lake env python3 -B run.py coleman
lake env python3 -B run.py modules
```

The combined Coleman run places the 143 source bodies in dependency order, with a section per file and the union of their mathlib imports. The separate module run compiles imports first and checks each file in its own import environment. Both use temporary project objects and invoke `leanchecker`. The combined run is faster. Neither rebuilds the entire mathlib dependency graph from first principles.

## Recorded results

| Check | Record |
|---|---|
| Coleman combined kernel replay, 776 dependency reports | [Log](records/coleman.txt) |
| Descent, interpolation, period and surface modules, 64 dependency reports | [Log](records/companions.txt) |
| Seven finite computations | [Log](records/tests.txt) |
| Three manuscripts, 34 pages | [Log](records/papers.txt) |

The reports are per displayed declaration. They use subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite runs include a [counterexample to unconditional lattice preservation](frey_mazur/review/collision_example.py), [small finite-field tests](frey_mazur/review/adversarial.py), [composite-level tests](frey_mazur/formal/exact_tests.py), [simultaneous constraints and the diagonal example](interpolation/example.py), [Kummer layers](decision/example.py), the [symmetric-cube calculation](kisin/casimir.py) and [all proper nonzero subspaces in the smallest allowed four-dimensional case](kisin/powers.py).
