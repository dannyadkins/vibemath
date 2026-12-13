# vibemath

## [Hodge Classes, Periods, and Arithmetic](collection/)

[Pisot units with full adelic image](collection/iii/adelic-pisot/adelic-pisot.pdf) constructs a single sequence of height tending to zero. For each fixed abelian scheme over an open rational line over the rationals, specialization at every sufficiently late term preserves the full joint image at all primes. [Proof guide](collection/iii/adelic-pisot/) · [Lean scope](collection/iii/adelic-pisot/lean/)

[Hilbert irreducibility along a sequence of Pisot units](collection/iii/pisot/pisot.pdf) gives a point of every degree $d\ge 2$, with height tending to zero. Each fixed connected finite étale cover of an open rational line over a number field eventually has connected fiber at these points. On curves the same construction preserves the joint Galois image at every power of any fixed finite set of primes.

[Integral cycle descent on ninefolds](collection/iv/ninefold/ninefold.pdf) shows how a single étale double cover can eliminate arbitrarily many independent obstructions to representing integral cohomology classes by cycles.

[Fields of definition and computation of Betti strata](collection/i/betti/betti.pdf) proves descent to the original number field for the families of cycles in Gao and Zhang’s Conjecture 7.1 (v2). [Proof guide](collection/i/betti/)

[Torsion outside the first Betti stratum](collection/iv/betti-torsion/torsion.pdf) answers the nontorsion question in Gao and Zhang’s Question 7.2 (v2) by constructing families with algebraic torsion specializations in every codimension.

[Contents and sources](collection/) · [Pisot construction](collection/iii/pisot/) · [Cycles](collection/iv/ninefold/) · [History](collection/history.md)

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
