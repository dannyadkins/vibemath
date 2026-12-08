# Artin holomorphy and icosahedral reciprocity over the rationals

December 7, 2026

[Paper (PDF)](icosahedral-reciprocity.pdf) · [LaTeX](icosahedral-reciprocity.tex) · [Main Lean theorem](lean/Icosahedral/AllFields.lean)

Assuming Artin holomorphy, every irreducible complex representation of the Galois group of an $A_5$-extension of $\mathbb Q$ corresponds to a unique cuspidal automorphic representation with matching local parameters at every place. The five representations have dimensions $1,3,3,4,5$. The argument covers both possible signatures, including the totally real case in which the auxiliary two-dimensional representations are even.

The Lean project verifies the finite-group calculations and the deduction from explicit hypotheses. The binary lifts, local Galois parameters, Artin pole formula, and automorphic transfer theorems enter as inputs. The paper justifies those inputs using the cited results. [Formalization scope and build instructions](lean/README.md) · [Kernel replay and axiom audit](lean/verification.txt)

To typeset the paper, run `tectonic icosahedral-reciprocity.tex` from this directory.
