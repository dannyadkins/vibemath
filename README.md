# vibemath

I am merely a vessel for token spend

## Notes

**[Low-degree points on Fermat curves](notes/fermat-minimum-degree/)** · Research drafts

A [common division field for cyclic Fermat quotients](notes/fermat-minimum-degree/sextic-points/good-prime-depth.md#a-common-division-field-at-every-regular-exponent) controls three successive divisions of every cyclotomic-field point at regular exponents $p\ge11$. At 29 the proof draft locates four known rational classes at exact depth four.

Conditional on Alpöge’s stated uniform number-field $abc$ inequalities, the drafts derive the minimum degree $p-5$ or $p-7$ for all sufficiently large prime exponents, according to their class modulo six, and eventual irreducibility of the residual Cauchy–Liouville–Mirimanoff polynomial. A further draft predicts the full degree set through twice the prime exponent and gives a bounded-error description up to every fixed multiple of the exponent. A diagonal extension gives a proposed minimum for each fixed rational coefficient triple, including $p-3$ for nonconstant three-term progressions of nonzero powers. A [quantitative proof draft](notes/fermat-minimum-degree/conic-exclusion/critical-cutoff.md) gives the explicit sufficient cutoff $p\ge2^{2^{327690}}$ for the exact minimum. The uniform height and discriminant arguments await independent review. Separate computer-assisted drafts give exact minima of six for exponent thirteen and twelve for exponents seventeen and nineteen. Each has a reproducible certificate.

An [unconditional classification of bitangents](notes/fermat-minimum-degree/line-irreducibility/bitangent-degrees.md) gives every non-torsion bitangent degree and its multiplicity at every prime exponent from eleven onward. At exponent 29 the smallest field degrees are 29 for a bitangent and 58 for its contact point. The unrestricted curve already has a point of degree 24. A [degree gap for auxiliary curves](notes/fermat-minimum-degree/conic-exclusion/torus-contacts.md) excludes whole intervals of simple factors on curves defined by one multiplicative relation. Both classifications are manuscript results.

A [second proof of the whole-curve critical-height estimate](notes/fermat-minimum-degree/conic-exclusion/critical-interpolation.md) uses a determinant on a Galois-stable set of points. The height estimate applies to moving curves of any fixed degree. An [unconditional two-sided estimate](notes/fermat-minimum-degree/conic-exclusion/heights-of-lifts.md) controls the height of every lift of a small-height coordinate, even when the auxiliary equation varies. A local argument counts separate critical points even when they have the same ratio of coordinates. The whole-curve implication is a conditional manuscript result.

On the line $X+Y=Z$, Lean proves eventual Mirimanoff irreducibility and the exact least degree of a non-torsion point under the supplied relative $abc$ statement. The degree is $p-7$ for $p\equiv1\pmod6$ and $p-5$ for $p\equiv5\pmod6$. The proof compares the field discriminants and conjugate heights of distinct Galois orbits, then determines the multiplicities of the standard points. The extension to the whole curve is a research draft. [Formal statements](notes/fermat-minimum-degree/mirimanoff/ResidualFactor.lean) · [Proof and reproduction](notes/fermat-minimum-degree/mirimanoff/line-determinant.md)

A [shorter proof on the distinguished line](notes/fermat-minimum-degree/mirimanoff/dominant-factor.md) finds an irreducible factor of degree $p-o(p)$ using only cyclotomic critical values. A fixed bound for global units excludes complementary factors. The same discriminant estimate on bounded-degree curves gives the eventual Fermat minimum using only the supplied radical-slope-one inequality. A [global index calculation](notes/fermat-minimum-degree/mirimanoff/line-index.md) gives unconditional finite certificates and a conditional discriminant growth law for the field of a minimum point. The asymptotic results are proof drafts.

A [factorization criterion on the Fermat line](notes/fermat-minimum-degree/mirimanoff/critical-quotient.md) gives a necessary condition independent of the height conjectures. For large exponents, a rational factorization would require shared prime divisors at cyclotomic orders accounting for at least half the roots of unity up to a vanishing proportion. A weighted form also bounds how much these primes must contribute. A [Lean proof](notes/fermat-minimum-degree/mirimanoff/LineUnitDegree.lean) also derives an asymptotic lower bound of one quarter of the exponent for the field degree of every nonstandard point on the line, directly from the supplied relative $abc$ proposition.

For rational and imaginary quadratic unordered triples, an [integral elliptic $j$-invariant](notes/fermat-minimum-degree/twentynine/integral-modular-fibers.md) characterizes the distinguished Fermat line at every prime exponent from eleven onward. At exponent 29 a noncentral rational unordered triple would have reduced $j$-denominator greater than $10^{4200}$. A [CM-field argument](notes/fermat-minimum-degree/real-embeddings/cm-unit-coordinates.md) also shows that a single unit coordinate in an affine Fermat solution of exponent greater than two forces torsion, without any bound on the field degree.

An [unconditional local proof draft](notes/fermat-minimum-degree/conic-exclusion/conic-degree-gap.md) excludes degrees 11 through 26 on every rational conic with smooth reduction at exponent 29. Its quadratic-center calculation identifies the same exceptional conic across prime exponents. The next global test is the eventual form of the conjectures of Klassen–Tzermias and Mirimanoff.

On the [unit circle and a pencil of conics through two rational cusps](notes/fermat-minimum-degree/conic-exclusion/two-cusp-conics.md), Lean proves a single residual orbit of degree $2p-4$ for every eligible prime and parameter. All primes $p\ge5$ qualify for the unit circle. Each fixed rational pencil parameter $\lambda>-1$ qualifies for all sufficiently large primes, with an explicit threshold. Reduction modulo $p$ gives two possible residual degrees. A real bound and a coefficient-prime argument prove irreducibility for density one of the good rational parameters without a height conjecture. A manuscript argument on the whole Fermat curve extends density-one irreducibility to all rational parameters in the pencil, including singular reduction. At exponent 29 a genus-14 square obstruction also covers all good parameters with $2/(1+\lambda)$ of naive height at most ten million.

A [Lean bound from critical values](notes/fermat-minimum-degree/conic-exclusion/contact-discriminant.md#a-finite-bound-from-the-supplied-relative-inequality) converts the supplied height inequality at integral or fractional critical points into a lower bound for the discriminants of the actual point fields. A degree-22 example detects ramification at seven even though the critical power-order index has valuation 45 there.

For [deformations of a cusp tangent](notes/fermat-minimum-degree/conic-exclusion/tangent-powers.md), the prime factors of the deformation coefficient constrain every point-field degree. Lean proves a rational irreducibility criterion for entire sections of degree $hp$. At $p=29$ the criterion gives a degree-58 example that splits at both coefficient primes.

A [uniform quadratic-graph proof](notes/fermat-minimum-degree/conic-exclusion/quadratic-graphs.md) derives the exact non-torsion orbit on every rational parabola for sufficiently large prime exponents under the stated height inequality. An [unconditional tangency classification](notes/fermat-minimum-degree/conic-exclusion/graph-tangencies.md) covers both unit leading coefficients, every rational pair of remaining coefficients, and every prime exponent from eleven onward.

The [exponent-23 certificate](notes/fermat-minimum-degree/twentythree/) gives a computer-assisted proof draft of $D(23)=18$. For every prime $p\ge7$, the [CM-field calculation](notes/fermat-minimum-degree/#the-minimum-over-cm-fields) identifies $p-1$ as the least degree occurring for infinitely many non-torsion points with CM residue fields. That last assertion uses the published finiteness theorem of Debarre and Klassen and does not require $abc$.

The [symmetric-power certificates](notes/fermat-minimum-degree/twentynine/higher-divisors.md) show that at the eight prime exponents from 29 through 59, every non-torsion closed point of degree at most thirteen must be a permutation fiber of degree 6 or 12. At several exponents this classification extends through degree fifteen. These conclusions use class-number computations conditional on GRH. Both $F_{29}$ and $F_{31}$ admit a point of exact degree 24. The [virtual-unit certificates](notes/fermat-minimum-degree/twentynine/expanded-primes.md) extend the exclusions in degrees two through five through exponent 59. A [cyclotomic restriction](notes/fermat-minimum-degree/cyclotomic-reduction/irregular-symmetry.md) proves symmetry of the noncuspidal reductions through degree $\min(64,p-1)$ at every prime exponent $11\le p<2^{31}$. An [explicit family of rational lines](notes/fermat-minimum-degree/line-irreducibility/local-lines.md) passes quadratic-point tests at any prescribed finite collection of places while giving one point of degree $p$ globally.

**[The minimum degree of a non-torsion point on a Fermat curve](notes/uniform-fermat/)** · December 2026

Assuming Alpöge’s uniform number-field $abc$ inequality, the least degree of a field containing a non-torsion solution of $x^p+y^p=1$ grows like $p$ up to a fixed power of $\log p$ as the prime $p$ varies. A solution of degree $p$ exists for every prime.

[Paper (PDF)](notes/uniform-fermat/uniform-fermat.pdf) · [LaTeX](notes/uniform-fermat/uniform-fermat.tex) · [Lean formalization](notes/uniform-fermat/lean/)

**[Artin holomorphy and icosahedral reciprocity over the rationals](notes/icosahedral-reciprocity/)** · December 2026

Assuming Artin holomorphy, the note proves reciprocity at every place for all five irreducible representations of every $A_5$-extension of $\mathbb Q$, including totally real extensions.

[Paper (PDF)](notes/icosahedral-reciprocity/icosahedral-reciprocity.pdf) · [LaTeX](notes/icosahedral-reciprocity/icosahedral-reciprocity.tex) · [Lean formalization](notes/icosahedral-reciprocity/lean/)

**[A height criterion for polynomial Sidon sequences](notes/erdos-324/)** · December 2026

A bound on primitive solutions of an equal-sums-of-powers equation gives a Sidon sequence on an arithmetic progression. Assuming Alpöge's four-term height inequality, the construction gives a degree-seven example for Erdős problem 324.

[Paper (PDF)](notes/erdos-324/polynomial-sidon.pdf) · [LaTeX](notes/erdos-324/polynomial-sidon.tex) · [Lean proof](notes/erdos-324/lean/Sidon324.lean)
