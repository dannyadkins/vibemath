# Short relations among vanishing cycles of nodal hypersurfaces

[Paper · 35 pages](nodes.pdf) · [Source](nodes.tex) · [Sign operators in Lean](NodeSigns.lean) · [Finite examples](nodecheck.py) · [Collection](../../)

Smoothing an ordinary double point produces a small sphere. As the singularity returns, the sphere shrinks to a point. The spheres at different nodes can satisfy linear relations in the homology of the smooth hypersurface. How many nodes are needed for $k$ independent relations?

## The minimum

Fix $r\ge 1$. For nodal hypersurfaces of sufficiently large degree $m$ in complex projective space $\mathbb P^{2r}$, and for $1\le k\le\epsilon_r m$ with a sufficiently small constant depending only on $r$, the minimum size of the union of the supports of $k$ independent rational relations is

$$
k(m-1)^r-\binom{k}{2}(m-1)^{r-1}.
$$

[Theorem 3](nodes.pdf#page=2) places no additional bound on the number of nodes outside the support. The same formula gives the minimum **total** node count for defect at least $k$, where defect is the dimension of the relation space. Equality in this second problem forces defect exactly $k$ and a configuration of $k$ linear $r$-planes in a common $(r+1)$-plane.

For example, two planes inside a common three-dimensional projective space in $\mathbb P^4$ meet in a line. A general hypersurface through both has $(m-1)^2$ nodes on each plane. Subtract the $m-1$ shared nodes on the line to get the sharp count for two relations.

## The largest family

[Theorem 17](nodes.pdf#page=22) gives a unique component of largest dimension in the closure of the locus of defect at least $k$ in this range. It comes from the same configurations. [Proposition 18](nodes.pdf#page=24) proves rationality of this component and smoothness at a general member of the germ preserving the nodes while allowing them to move. The theorem does not assert that the whole locus is irreducible. [Theorem 15](nodes.pdf#page=18) and Theorem 17 also treat prescribed lower bounds on the first $k$ degrees of integral subvarieties.

For one relation in $\mathbb P^4$ the minimum and the plane at equality are due to Cheltsov. [Kloosterman, Theorems 1.1, 1.2 and 1.4](https://doi.org/10.1007/s00209-021-02814-7) treats this case and the plane-or-quadric bound, and establishes the maximal dimension for positive defect in higher dimensions for large degree. The paper here treats support, growing $k$ and uniqueness without a Hilbert-function conjecture. It gives no optimal threshold for $m$.

## Checking the proof

1. **Extraction, pp. 4–10.** The marked nodes carry signs under transport. One Hessian perturbation can separate a marked coordinate from any one other coordinate unless the relevant differentials are isotropic. Interpolation forces a square determinant. The global invariant cycle theorem then gives representatives on the base locus. When returning to the original divisor, the link argument also tracks zeros at the unmarked nodes.
2. **Counting, pp. 12–20.** The conormal determinant must extend on the original reduced variety, including at singular points. The trace calculation on page 14 does this before the count of apparent double points. Independent coefficient functionals allow the subsequent subtraction of overlaps.
3. **Dimension, pp. 20–26.** Enlarge the incidence to the full system through a general tuple. The exclusion of additional low-degree subvarieties makes the map generically finite. Compare the parameter bound with the extra Hilbert function contribution for a union spanning too large a space.
4. **Detection, pp. 26–35.** The final results concern primitive classes and singular loci, including tests in good reductions. Lifting in Corollary 21 excludes a finite set of primes depending on the degree bound. Producing the required detecting divisors from Hodge type alone remains open.

## Reproduction

Run `python3 nodecheck.py` for seven split configurations over the field of 1,009 elements. The script compares the count, the Hilbert series and direct evaluation ranks. It tests neither generality nor the deformation argument.

[NodeSigns.lean](NodeSigns.lean) proves five statements about linear operators, including `NodeSigns.isolate` and `NodeSigns.fixed_of_blocks`. They use stability of a subspace under the specified diagonal operators and the indicated character hypotheses. The geometric construction of the operators and the extraction and extremal theorems are written proofs. From the repository root with the [pinned Lean project](../../../notes/abelian-varieties/verification/) built, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/i/nodes/replay.sh
```

The [script](replay.sh) uses Lean 4.36.0 and kernel replay. The five axiom reports list only propositional extensionality, classical choice and quotient soundness. Build the paper with `tectonic --untrusted nodes.tex`. Danny Adkins directs the project. OpenAI Codex developed the argument, manuscript and checks.
