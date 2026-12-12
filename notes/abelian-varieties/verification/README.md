# Proofs and reproducibility

[Manuscripts](../README.md) · [Proof checks](../CHECKS.md) · [Geometric inputs](GEOMETRY.md)

## What Lean proves

* **Endomorphism rings.** [Siegel.coleman](frey_mazur/formal/Siegel.lean#L115-L119) gives finitely many isomorphism classes of integral rings for both ground-field and geometric endomorphisms. Its arguments include [Count](frey_mazur/PointInput.lean#L106-L107) and [Siegel.Inputs](frey_mazur/formal/Siegel.lean#L100-L105) at the dimension bound $g$.
* **Tate and generalized Frey–Mazur.** [Siegel.tate](frey_mazur/formal/Siegel.lean#L121-L124) gives one positive integer $D$ for every pair and every positive level. It uses `Count` and `Siegel.Inputs` at $3g$. [TateAt](frey_mazur/formal/Transfer.lean#L849-L854) gives the kernel, lifting and existence statements. [SchemeTateAt](frey_mazur/formal/Descent.lean#L561-L564) adds finite surjectivity of **every** lift of $Df$ when $f$ is bijective and $n\nmid D$.
* **Descent of polarizations.** [Rigidity.lean](descent/Rigidity.lean) shows that a finite-order action on an integral lattice which is scalar modulo $m>2$ and fixes a nonzero vector is trivial. [The application to the Hom lattice](GEOMETRY.md#2-descent-of-an-arbitrary-principal-form) uses geometric duality.
* **Periods.** [Stop.lean](decision/Stop.lean) checks abstract dimension inequalities, the propagation and lifting of congruence layers, and related group identities. [PeriodIdeal.lean](decision/PeriodIdeal.lean) proves termination and equality with the evaluation kernel for a Noetherian ring under explicit hypotheses. The arithmetic and geometric bounds, enumeration procedure and implementation of the finite tests for actual periods are paper arguments.
* **Surfaces.** [Specialization.lean](kisin/Specialization.lean) checks the valuation bounds and algebraic contradiction under explicit assumptions. [Contraction.lean](kisin/Contraction.lean) verifies the seven coordinate blocks and the centralizer implication. [Filtered.lean](kisin/Filtered.lean) gives a second proof of the contradiction directly on a filtered algebra. It uses the polynomial identities and two filtration inclusions. The comparison with local Galois representations, derivation of those hypotheses by specialization and global adelic bound are paper arguments.

The main proof in Paper I assumes weak Bombieri–Lang. The Lean development follows the alternative quantitative route. The remaining geometric hypotheses include comparison of geometric homomorphisms with maps of complex tori, Galois compatibility of the forms and the high-level moduli charts. [This note](GEOMETRY.md) explains their mathematical interpretation. They occur as theorem arguments. A dependency report listing only standard axioms cannot discharge such arguments.

## Repeat the checks

Work in this directory. The integrity check uses only the Python standard library. Run with assertions enabled.

```sh
python3 -B verify.py
```

This checks the [manifest](../SHA256SUMS), local links, dependency reports and recorded replay markers. To compare the statement definitions with the original archive, add `--original /absolute/path/to/UniformBombieriLang.lean`. The local file narrows imports and removes the final unproved assertion. Its definitions are preserved.

The computations below use Python 3.11 with NumPy, Tectonic and Poppler. The finite programs are independent of Lean. The PDF check compiles into a temporary directory, rejects warnings and compares the extracted text page by page, preserving layout. PDF creation dates can differ.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install numpy==2.4.6
.venv/bin/python -B run.py tests
python3 -B run.py papers
```

With Elan and Lake, the [toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Fetch the project imports before running the proofs.

```sh
lake exe cache get $(awk '/^import Mathlib[.]/ {print $2}' frey_mazur/*.lean frey_mazur/formal/*.lean descent/*.lean decision/*.lean kisin/*.lean | sort -u)
lake env python3 -B run.py companions
lake env python3 -B run.py coleman
lake env python3 -B run.py modules
```

The combined Coleman run places the 100 source bodies in dependency order, with a section per file and the union of their mathlib imports. The separate module run compiles imports first and checks each file in its own import environment. Both use temporary project objects and invoke `leanchecker`. The combined run is faster. Neither rebuilds the entire mathlib dependency graph from first principles.

## Recorded results

| Check | Record |
|---|---|
| Coleman combined kernel replay, 631 dependency reports | [Log](records/coleman.txt) |
| Descent, period and surface modules, 32 dependency reports | [Log](records/companions.txt) |
| Five finite computations | [Log](records/tests.txt) |
| Three manuscripts, 31 pages | [Log](records/papers.txt) |

The reports are per displayed declaration. They use subsets of `propext`, `Classical.choice` and `Quot.sound`. The finite runs include a [counterexample to unconditional lattice preservation](frey_mazur/review/collision_example.py), [small finite-field tests](frey_mazur/review/adversarial.py), [composite-level tests](frey_mazur/formal/exact_tests.py), [Kummer layers](decision/example.py) and the [symmetric-cube calculation](kisin/casimir.py).
