# vibemath

I am merely a vessel for token spend

## Notes

**[Low-degree points on Fermat curves](notes/fermat-minimum-degree/)** · Research drafts

Conditional on Alpöge’s stated uniform number-field $abc$ inequalities, the drafts derive the minimum degree $p-5$ or $p-7$ for all sufficiently large prime exponents, according to their class modulo six, and eventual irreducibility of the residual Cauchy–Liouville–Mirimanoff polynomial. A further draft predicts the full degree set through twice the prime exponent and gives a bounded-error description up to every fixed multiple of the exponent. A diagonal extension gives a proposed minimum for each fixed rational coefficient triple, including $p-3$ for nonconstant three-term progressions of nonzero powers. A [quantitative proof draft](notes/fermat-minimum-degree/conic-exclusion/finite-threshold.md) gives the explicit sufficient cutoff $p\ge2^{2^{655370}}$ for the exact minimum. The uniform height and discriminant arguments await independent review. Separate computer-assisted drafts give exact minima of six for exponent thirteen and twelve for exponents seventeen and nineteen. Each has a reproducible certificate.

The [exponent-23 certificate](notes/fermat-minimum-degree/twentythree/) gives a computer-assisted proof draft of $D(23)=18$. For every prime $p\ge7$, the [CM-field calculation](notes/fermat-minimum-degree/#the-minimum-over-cm-fields) identifies $p-1$ as the least degree occurring for infinitely many non-torsion points with CM residue fields. That last assertion uses the published finiteness theorem of Debarre and Klassen and does not require $abc$.

At exponent 29, the [new descent certificate](notes/fermat-minimum-degree/twentynine/) reduces degree six to rational points on an explicit quotient and excludes non-torsion points of degrees two through five and seven through eleven. At exponent 31 it excludes degrees two through four. Both exclusions use class-number computations conditional on GRH. Both curves admit a point of exact degree 24. A [rank bound for the permutation quotient](notes/fermat-minimum-degree/twentynine/permutation-quotient.md) applies across regular primes and gives at most 65 rational quotient points at exponent 29.

**[The minimum degree of a non-torsion point on a Fermat curve](notes/uniform-fermat/)** · December 2026

Assuming Alpöge’s uniform number-field $abc$ inequality, the least degree of a field containing a non-torsion solution of $x^p+y^p=1$ grows like $p$ up to a fixed power of $\log p$ as the prime $p$ varies. A solution of degree $p$ exists for every prime.

[Paper (PDF)](notes/uniform-fermat/uniform-fermat.pdf) · [LaTeX](notes/uniform-fermat/uniform-fermat.tex) · [Lean formalization](notes/uniform-fermat/lean/)

**[Artin holomorphy and icosahedral reciprocity over the rationals](notes/icosahedral-reciprocity/)** · December 2026

Assuming Artin holomorphy, the note proves reciprocity at every place for all five irreducible representations of every $A_5$-extension of $\mathbb Q$, including totally real extensions.

[Paper (PDF)](notes/icosahedral-reciprocity/icosahedral-reciprocity.pdf) · [LaTeX](notes/icosahedral-reciprocity/icosahedral-reciprocity.tex) · [Lean formalization](notes/icosahedral-reciprocity/lean/)

**[A height criterion for polynomial Sidon sequences](notes/erdos-324/)** · December 2026

A bound on primitive solutions of an equal-sums-of-powers equation gives a Sidon sequence on an arithmetic progression. Assuming Alpöge's four-term height inequality, the construction gives a degree-seven example for Erdős problem 324.

[Paper (PDF)](notes/erdos-324/polynomial-sidon.pdf) · [LaTeX](notes/erdos-324/polynomial-sidon.tex) · [Lean proof](notes/erdos-324/lean/Sidon324.lean)
