# vibemath

## [Hodge Classes, Periods, and Arithmetic](collection/)

Can a single algebraic point preserve a family’s full Galois image? How large can a Brauer group become when the field grows? When do two integrals give exactly the same number?

[Reader’s guide](collection/guide.md) · [Ten results and their hypotheses](collection/status.md) · [Full contents and sources](collection/) · [Editions and credits](collection/history.md) · [Download](https://github.com/dannyadkins/vibemath/archive/refs/heads/main.zip)

| Selected papers | Main result |
|---|---|
| [Uniform Hodge Zilber–Pink](collection/i/uniform-hodge/) | Fix the embedded base and bound the variation’s rank and the input degree. Under comparison (U) and geometric origin (G) for simple constituents, both lists of optima have bounded total degree. An extra constant summand may have arbitrary rank if its flag-orbit dimension is bounded. |
| [Integral tropical Hodge classes](collection/iv/integral-tropical/) | On every real translation torus, in every degree, signed integral balanced cycles represent exactly the integral diagonal classes killed by the real eigenwave. |
| [Weil classes for the Eisenstein field](collection/iv/eisenstein/) | A theta-divisor deformation proof of [Severn’s two statements](https://hexagonmath.org/pdf/2610.00387v2#page=2) on the Weil plane for $\mathbb Q(\sqrt{-3})$ on split eightfolds and sixfolds of any discriminant. |
| [The first exceptional Hodge class](collection/i/exceptional/) | Sharp asymptotic growth of the first power on which divisors fail to generate the rational Hodge ring, maximized over finite indices in bounded dimension for simple abelian varieties. |
| [Specialization on arithmetic curves](collection/iii/specialization/) | Fix an abelian scheme over a smooth geometrically connected curve over a number field $k$. Outside one sparse set of points $x$ for each $d$, the adelic index in the family image is at most $d^{3+o(1)}$ over every extension $L/k(x)$ with $[L:k]\le d$. |
| [Pisot units with full adelic image](collection/iii/adelic-pisot/adelic-pisot.pdf) | A sequence of algebraic units of degrees $d\ge2$ and height tending to zero eventually preserves the full joint image at every prime for each fixed abelian scheme on an open rational line over the rationals. |
| [Brauer groups of K3 surfaces](collection/iii/brauer-growth/growth.pdf) | Matching growth bounds for a fixed projective K3 surface over a field finitely generated over the rationals, including all forms. |
| [Simply connected varieties and algebraic correspondences](collection/iv/simply-connected/simply.pdf) | A reduction of the rational Hodge conjecture in each dimension $n\ge2$ to simply connected varieties with ample canonical bundle. |
| [Comparison at a fixed Hodge fiber](collection/i/comparison/) | Under the fixed-prime inputs of [Theorem 1](collection/i/comparison/mixed.tex#L44-L125), one finite extension makes the Galois image Zariski dense in the Mumford–Tate group at every prime for a fixed geometric system. A common rational Hodge conjugate at all primes requires the additional inputs of [Corollary 3](collection/i/comparison/mixed.tex#L1241-L1248). |
| [Deciding equality of periods](collection/ii/period-decision/decision.pdf) | Assuming [model-uniform comparison](collection/ii/period-decision/), a terminating procedure determines all algebraic relations among periods specified by absolutely convergent integrals. |

Danny Adkins directs the project. OpenAI Codex developed arguments, manuscripts and checks. The paper guides describe the external assumptions and the scope of each formal proof.

## [Abelian varieties and 1-periods](notes/abelian-varieties/)

**13 December 2026** · Three papers and a supplement for review

| Paper | Result |
|---|---|
| [From Bombieri–Lang to Coleman’s conjecture](notes/abelian-varieties/coleman/coleman.pdf) | Assuming weak Bombieri–Lang, finiteness of endomorphism rings, uniform integral Tate maps at every finite level and generalized Frey–Mazur in arbitrary dimension. |
| [Algebraic independence of 1-periods](notes/abelian-varieties/periods/periods.pdf) | An algorithm for the ideal of polynomial relations, assuming the stated monodromy equality and period lower bound. |
| [Adelic uniformity for abelian surfaces](notes/abelian-varieties/surfaces/surfaces.pdf) | A uniform index bound over the field defining all geometric endomorphisms, using the discriminant bound of the first paper. |

The [supplement to Paper I](notes/abelian-varieties/uniformity/uniformity.pdf) assumes effective non-density over $\mathbb Q$. It gives a computable bound on the number of rational points of a smooth projective geometrically integral curve of genus $g\ge 2$ in terms of $g$ and the field degree. Combined with Paper I, it also makes the common Tate multiplier computable.

[Corollary 12 of Paper III](notes/abelian-varieties/surfaces/surfaces.pdf#page=18) bounds torsion levels with symmetric-power image in every dimension, independently of Bombieri–Lang.

[The five statements](notes/abelian-varieties/) · [Proof checks and references](notes/abelian-varieties/CHECKS.md) · [Lean scope and reproducibility](notes/abelian-varieties/verification/)

## Notes

**[The minimum degree of a non-torsion point on a Fermat curve](notes/uniform-fermat/)** · December 2026

Assuming Alpöge’s uniform number-field $abc$ inequality, the least degree of a field containing a non-torsion solution of $x^p+y^p=1$ grows like $p$ up to a fixed power of $\log p$ as the prime $p$ varies. A solution of degree $p$ exists for every prime.

[Paper (PDF)](notes/uniform-fermat/uniform-fermat.pdf) · [LaTeX](notes/uniform-fermat/uniform-fermat.tex) · [Lean formalization](notes/uniform-fermat/lean/)

**[Artin holomorphy and icosahedral reciprocity over the rationals](notes/icosahedral-reciprocity/)** · December 2026

Assuming Artin holomorphy, the note proves reciprocity at every place for all five irreducible representations of every $A_5$-extension of $\mathbb Q$, including totally real extensions.

[Paper (PDF)](notes/icosahedral-reciprocity/icosahedral-reciprocity.pdf) · [LaTeX](notes/icosahedral-reciprocity/icosahedral-reciprocity.tex) · [Lean formalization](notes/icosahedral-reciprocity/lean/)

**[A height criterion for polynomial Sidon sequences](notes/erdos-324/)** · December 2026

A bound on primitive solutions of an equal-sums-of-powers equation gives a Sidon sequence on an arithmetic progression. Assuming Alpöge's four-term height inequality, the construction gives a degree-seven example for Erdős problem 324.

[Paper (PDF)](notes/erdos-324/polynomial-sidon.pdf) · [LaTeX](notes/erdos-324/polynomial-sidon.tex) · [Lean proof](notes/erdos-324/lean/Sidon324.lean)
