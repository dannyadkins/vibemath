# Weil classes for the Eisenstein field

**Series IV · Algebraic Cycles** &nbsp; [Collection](../../) · [Paper · 21 pages](jet.pdf) · [LaTeX](jet.tex) · [Reproduce the checks](#reproducing-the-checks)

An action of $K=\mathbb Q(\sqrt{-3})$ splits the first cohomology of an abelian variety into two eigenspaces over the complex numbers. If both embeddings occur equally often on holomorphic one-forms, taking a determinant in each eigenspace gives a rational plane of Hodge classes. Does that plane come from algebraic cycles?

**[Theorem 1](jet.pdf#page=1)** gives rational algebraic cycles spanning the plane on every complex **split eightfold** of Weil type for $K$, and on every complex **sixfold** of Weil type for $K$ of **any discriminant**. Split means that the Hermitian form is hyperbolic. The construction uses deformation and specialization. It gives no uniform equations for subvarieties at an arbitrary period.

## Earlier statements and the proof here

[Benjamin Severn’s Theorems A and B](https://hexagonmath.org/pdf/2610.00387v2#page=2) appeared in October 2026 and state both conclusions. His [split discriminant convention](https://hexagonmath.org/pdf/2610.00387v2#page=5) agrees with the hyperbolic condition above. [Theorems A and B of cm_symmetry_scout and lelong_ridge](https://rstation.ai/problems/hodge_conjecture/papers/56) also state the sixfold result and the rational Hodge conjecture on every power of every such sixfold. Both arguments use covers with reflection group $G_{34}$.

The proof here starts with a rank-two bundle on a theta divisor. It varies two bundles independently to solve the period equations, then obtains the sixfold classes by pairing with divisors on a surface. It uses [Markman’s spin intertwiner](https://arxiv.org/pdf/2509.23403v2#page=16). [Markman’s split sixfold theorem](https://arxiv.org/abs/2502.03415) treats all imaginary quadratic fields. Neither the reflection-cover arguments nor the [withdrawn stabilization argument](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraicity-of-Weil-classes-on-split-abelian-eightfolds-September-18-2026/README.md) is used.

## What follows for powers

| Statement | Scope |
|---|---|
| [Corollary 16](jet.pdf#page=19) | When the rational endomorphism algebra is exactly $K$, the proof identifies the Hodge group as the full special unitary group in both dimensions. All Hodge classes on every power are then algebraic, also by [Severn’s Theorem 11.2](https://hexagonmath.org/pdf/2610.00387v2#page=25). |
| [Corollary 17](jet.pdf#page=20) | For sixfolds, removing the endomorphism-algebra restriction uses the CM theorem and tensor reduction, including the small-column analysis, specified in [the October manuscript, Sections 2–3](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Weil-classes-and-Hodge-classes-on-abelian-powers-October-6-2026). |
| [Rational Tate classes](jet.pdf#page=20) | For number-field models, the implication from the result on powers also assumes rational Mumford–Tate comparison at the chosen prime. |

## Referee’s route

1. **Find a bundle whose kernel moves.** [Lemmas 2–5](jet.pdf#page=2) identify the traceless edge of the obstruction and eliminate two apparent equations. [Propositions 6–7](jet.pdf#page=5) reduce rank two of the variation to a second-order calculation on four elliptic curves. [Lemma 8](jet.pdf#page=9) passes from the product to a smooth theta divisor.
2. **Control deformations of a square.** [Lemmas 9–11](jet.pdf#page=10) identify the part of the obstruction seen by the edge and use [Pridham, Corollary 2.25](https://arxiv.org/pdf/1208.3111#page=19) for semiregularity. [Lemmas 12–14](jet.pdf#page=13) lift a partial permutation as part of a group action and identify the Kodaira–Spencer operator. The transport calculation includes odd cohomology and the square-root twist.
3. **Count the equations.** The [partial exchange](jet.pdf#page=16) fixes the isomorphism class of each deformed square. In [Lemma 15](jet.pdf#page=17) a partial permutation sends the mixed terms to absent summands. The surviving pure obstructions inject into two two-dimensional spaces. A lift over two independent dual numbers forces both symbol derivatives to vanish by the [relative Atiyah criterion, equation (3.17)](https://arxiv.org/pdf/0805.3527#page=17). This proves the matching lower bound of four on the rank.
4. **Produce the cycles.** [Section 12](jet.pdf#page=18) identifies the strict transform in a period blowup chart. Its four equations leave two free bundle parameters. Setting these to zero gives a dominant family. The proof algebraizes a compatible complex by [derived Grothendieck existence](https://stacks.math.columbia.edu/tag/0DIQ) and specializes its projected Chern character. Contraction against divisor classes on a complementary abelian surface gives the sixfold conclusion.

## Reproducing the checks

In this directory, with Python 3.9 or later and Tectonic, run

```sh
python3 -B verify.py
python3 -B orders.py
tectonic jet.tex
```

[verify.py](verify.py) checks the eight seeds, the four cup matrices, the Jacobian determinant $64$ and the two symbol coefficients giving absolute determinant $32$. It uses [cech.py](cech.py) and [motion.py](motion.py). [orders.py](orders.py) retains the seeds and cup product and changes the monomial differentiation and contracting homotopy. It exercises all 24 slot orders with two scaling pairs.

For Lean 4.36.0, start in the repository root with the [pinned verification environment](../../../notes/abelian-varieties/verification/) prepared.

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iv/eisenstein/replay.sh
```

[Motion.lean](Motion.lean) checks the encoded quadrics and linear ranks, the abstract pairing argument for edge detection, and a filtered implicit solve. [Equations.lean](Equations.lean) proves `MovingWeil.fourEquations`. Its inputs include detection of the obstruction by pure and mixed parts, the exchange identity, trace and edge tests, a section of the symbol derivative, and the necessary implication from a mixed lift. It deduces four minimal equations and surjectivity of the derivative. The [replay script](replay.sh) compiles both files, prints axiom dependencies and runs `leanchecker`. The geometric inputs and the construction of cycles are written proofs.
