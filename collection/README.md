# Hodge Classes, Periods, and Arithmetic

An integral can be approximated to a million places without settling whether it vanishes. A family of equations can have symmetries that disappear as soon as a parameter is assigned a value. These papers ask when finite data suffice to decide an exact question.

[Reader’s guide](guide.md) · [Ten results and their hypotheses](status.md) · [Editions and credits](history.md) · [Download the repository](https://github.com/dannyadkins/vibemath/archive/refs/heads/main.zip)

| Start here | What to look for |
|---|---|
| [Weil classes for the Eisenstein field](iv/eisenstein/jet.pdf) · 21 pages | On a split eightfold or any sixfold of Weil type for $\mathbb Q(\sqrt{-3})$, the determinant classes come from rational algebraic cycles. [Proof guide](iv/eisenstein/) |
| [The first exceptional Hodge class](i/exceptional/index.pdf) · 12 pages | On one simple abelian variety, divisors generate all rational Hodge classes on every power below $2^{7127}$ and fail for the first time on that power. [Growth theorem](i/exceptional/) |
| [Torsion outside the first Betti stratum](iv/betti-torsion/torsion.pdf) · 2 pages | A cycle can take values of every sufficiently large finite order even though its local Betti fibers are discrete. [Example](iv/betti-torsion/) |
| [Pisot units with full adelic image](iii/adelic-pisot/adelic-pisot.pdf) · 9 pages | One sequence preserves the entire Galois action on torsion, eventually for each fixed abelian scheme over an open rational line over the rationals. [Construction](iii/adelic-pisot/) |
| [Simply connected varieties and algebraic correspondences](iv/simply-connected/simply.pdf) · 11 pages | In dimension $n\ge2$ the construction recovers the rational Chow motive except for the Picard and dual Picard pieces. [Proof guide](iv/simply-connected/) |
| [Deciding equality and algebraic relations of periods](ii/period-decision/decision.pdf) · 10 pages | Assuming [model-uniform comparison](ii/period-decision/), a way to tell when two integrals agree exactly and to find all their polynomial relations. |

The contents below include earlier papers under their original hypotheses. A link to a Lean or computational check specifies which steps it covers. [How to read the evidence](guide.md#checking-a-result)

## I. The Arithmetic of Hodge Classes

**Uniform Hodge Zilber–Pink with arbitrary constant parameters.** Under [comparison (U) and the geometric hypothesis (G)](i/uniform-hodge/), one bound on the sum of degrees of optima works on a fixed embedded base at bounded rank and input degree. The constant summand needs only a bound on the dimension of its flag orbit. The theorem includes isolated points and treats the base and period defects separately. [Paper](i/uniform-hodge/uniform.pdf) · [Source](i/uniform-hodge/uniform.tex) · [Density criterion and proof guide](i/uniform-hodge/)

**The first exceptional Hodge class.** Among simple complex abelian varieties of dimension at most $g$, the logarithm of the largest finite first power on which divisors fail to generate the rational Hodge ring is asymptotic to $\tfrac12\sqrt g\log g$. The same holds for the largest finite first exceptional codimension across all powers. [Paper](i/exceptional/index.pdf) · [Source](i/exceptional/index.tex) · [Examples and proof checks](i/exceptional/)

**Conjugating a Hodge class.** Under the [adelic and geometric comparison inputs](i/comparison/) of §1, the transported dyadic class on a conjugate smooth projective variety over $\overline{\mathbb Q}$ comes from a rational Hodge class with the conjugated de Rham coordinates. Section 7 treats complex points under additional hypotheses. [Paper](i/comparison/comparison.pdf) · [Source](i/comparison/comparison.tex) · [Proof map](i/comparison/companions/guide.pdf)

**Mumford–Tate comparison at all primes.** For a fixed geometric system as in Theorem 1, the [specified December results and constructions](i/comparison/) imply equality of the connected groups at every prime after one finite extension. For fixed degree and subgroup index bound, the integral equations agree at every power of all sufficiently large primes. [Paper](i/comparison/mixed.pdf) · [Source](i/comparison/mixed.tex) · [Supporting proofs and Lean scope](i/comparison/)

**Short relations among vanishing cycles.** For fixed $r\ge1$, sufficiently large $m$ and $1\le k\le\epsilon_r m$, the minimum support of $k$ independent relations for a nodal degree-$m$ hypersurface in $\mathbb P^{2r}$ is $k(m-1)^r-\binom{k}{2}(m-1)^{r-1}$. The locus with defect at least $k$ also has a unique component of largest dimension. [Paper](i/nodes/nodes.pdf) · [Source](i/nodes/nodes.tex) · [Proof guide and checks](i/nodes/)

**Fields of definition of Betti strata.** For the families of cycles in Gao and Zhang’s §7, the reduced strata are defined over the original number field. The argument computes local fiber dimension by geometric monodromy and gives [Conjecture 7.1 in v2](https://arxiv.org/pdf/2601.11805v2#page=22). [Paper](i/betti/betti.pdf) · [Source](i/betti/betti.tex) · [Proof guide](i/betti/)

**Hodge–Tate weights from congruences.** How much of a characteristic-zero restriction can be seen on finite torsion? Theorem 9 of the surface paper studies polynomial identities on the Galois image at a fixed prime and their consequences for the Hodge–Tate cocharacter. [Paper, p. 15](../notes/abelian-varieties/surfaces/surfaces.pdf#page=15) · [Source](../notes/abelian-varieties/surfaces/surfaces.tex) · [Checks](../notes/abelian-varieties/CHECKS.md)

## II. Periods and Transcendence

**Hyperbolic volume multiplicities and the dilogarithm.** Under point comparison (P) and finiteness (F), a bound depending only on $V,r$ counts the hyperbolic three-manifolds of volume at most $V$ whose volumes lie in any one field of transcendence degree at most $r$. In a bounded interval there are arbitrarily large algebraically independent sets of closed manifold volumes. [Paper](ii/volumes/volumes.pdf) · [Source](ii/volumes/volumes.tex) · [Hypotheses and proof guide](ii/volumes/)

**Five arguments for the polylogarithm.** For $u^5-2u-47=0$, put $z=u/(2(u-1))$. Under [the joint period orbit hypothesis](ii/conjugate-paths/), the classical polylogarithms of all orders at least two at these five arguments are jointly algebraically independent, even over logarithms of algebraic numbers and multiple polylogarithms at solvable algebraic data. [Paper](ii/conjugate-paths/words.pdf) · [Source](ii/conjugate-paths/words.tex) · [Exact tests and Lean](ii/conjugate-paths/)

**Specializing geometric period torsors.** Under the pencil and action hypotheses the joint path translations on all conjugates form exactly the kernel of the sum in the abelianization. The relative Nori group follows without an orbit hypothesis. The numerical locus needs the orbit hypothesis. [Paper](ii/conjugate-paths/specialization.pdf) · [Source](ii/conjugate-paths/specialization.tex) · [Scope and checks](ii/conjugate-paths/)

**Bit complexity of integration.** In each fixed format, absolutely convergent rational integrals on semialgebraic domains can be approximated in time polynomial in the input bit length and precision. **Exact** tests in polynomial time require the separate separation and description bounds of §4. [Paper](ii/integration/precision.pdf) · [Source](ii/integration/precision.tex) · [Examples and Lean scope](ii/integration/)

**Defining periods in the real exponential field.** Under the closure formula (X), naming all real periods by integral codes gives a decidable theory exactly when the original theory and equality of the integrals are decidable. Testing definability from parameters uses (X), the full relation algorithm (E) and the joint orbit inclusion (O). [Paper](ii/named-periods/definitions.pdf) · [Source](ii/named-periods/definitions.tex) · [Comparison inputs](ii/named-periods/)

**Deciding equality and algebraic relations of Kontsevich–Zagier periods.** Assuming OpenAI’s comparison theorem 7.6 in setting R with the hypotheses in §2, a terminating procedure computes all algebraic relations among any finite list of periods given by absolutely convergent integrals. This includes equality in [Problem 1 of Kontsevich and Zagier](https://www.ihes.fr/~maxim/TEXTS/Periods.pdf). [Paper](ii/period-decision/decision.pdf) · [Source](ii/period-decision/decision.tex) · [Proof guide](ii/period-decision/)

**Exponentials over the field of periods.** Assuming OpenAI’s finite-precision comparison theorem 7.6 in setting U for the joint systems in §1, $e$ is transcendental over the field of all ordinary periods. A separate argument computes the relative differential rank for arbitrary tuples. See also [Long and Le Blanc, §8](https://hexagonmath.org/pdf/2612.01535v1#page=18), especially Proposition 8.1 and Corollary 8.3. [Short proof](ii/exponentials/exponentials.pdf#page=3) · [Source](ii/exponentials/exponentials.tex) · [Hypothesis and checks](ii/exponentials/)

**A shuffle theorem for elliptic and higher genus integrals.** Under either geometric test, all relations on the formal words over the specified even Nori coefficients follow from the unit and shuffle identities. For the actual integrals the paper assumes OpenAI’s joint period orbit bound, Theorem 7.3. The first page gives an example on $y^2=x^3-25x$. [Paper](ii/shuffle/shuffle.pdf) · [Source](ii/shuffle/shuffle.tex) · [Scope and Lean checks](ii/shuffle/)

**Algebraic independence of 1-periods.** The question is whether all polynomial relations among specified integrals can be computed from exact input. The algorithm assumes the dyadic Mumford–Tate equality for the indicated 1-motives and the period orbit lower bound. [Paper](../notes/abelian-varieties/periods/periods.pdf) · [Source](../notes/abelian-varieties/periods/periods.tex) · [Worked example](../notes/abelian-varieties/verification/decision/example.py)

## III. Uniformity in Arithmetic Geometry

**Specialization on arithmetic curves.** For any fixed abelian scheme over a smooth geometrically connected curve over a number field $k$, one sparse exceptional set for each degree bound $d$ suffices at all primes. Over all point fields and extensions of total degree at most $d$ over $k$, the index in the family image is at most $d^{3+o(1)}$ and the geometric commutator index is at most $d^{2+o(1)}$. [Paper](iii/specialization/all.pdf) · [Source](iii/specialization/all.tex) · [Sharp elliptic bounds and Lean checks](iii/specialization/)

**Sparse exceptions to uniform Galois orders.** For each $\epsilon>0$, after removing $O_{g,\epsilon}(X^\epsilon)$ geometric classes up to stable Faltings height $\log X$, integral Tate maps and Frey–Mazur admit uniform bounds over number fields of bounded degree. The range includes all geometrically simple varieties through dimension seven and in every prime dimension. A separate estimate counts pairs before any deletion. [Paper](iii/sparse-orders/scarcity.pdf) · [Source](iii/sparse-orders/scarcity.tex) · [Quantifiers and checks](iii/sparse-orders/)

**Detecting small Galois images by Frobenius.** With full symplectic similitude Mumford–Tate group, one sparse deletion for fixed dimension, field-degree and counting bounds gives a common adelic commutator level for bounded lists of surviving pairwise geometrically nonisogenous factors. A separate theorem finds a Frobenius with maximal Weyl group at polylogarithmic norm on fine moduli, with a sparse exceptional set. [Paper](iii/frobenius/sieve.pdf) · [Source](iii/frobenius/sieve.tex) · [Quantifiers and checks](iii/frobenius/)

**Abelian quotients in semisimple adelic groups.** For open subgroups of $\mathrm{GL}_2(\widehat{\mathbb Z})$ of index at most $X$, the largest commutator index in $\mathrm{SL}_2(\widehat{\mathbb Z})$ is asymptotic to $e^{2\gamma}X^2(\log\log X)^2/\zeta(2)$. The largest least principal level is asymptotic to $e^\gamma X\log\log X$. One family with full determinant realizes both equivalents. [Paper](iii/commutators/levels.pdf) · [Source](iii/commutators/levels.tex) · [Proof guide and checks](iii/commutators/)

**Counting by the number of bad places.** Fix a number field and a dimension or genus bound. Assuming bounded-degree Vojta with empty divisor, at most $\exp(o(s))$ geometric classes of abelian varieties or curves of genus at least two have good reduction outside $s$ given finite places. The semistable case counts ground-field classes as well. [Paper](iii/shafarevich/shafarevich.pdf) · [Source](iii/shafarevich/shafarevich.tex) · [Proof guide and Lean](iii/shafarevich/)

**A prescribed set of bad primes.** Assume bounded-degree Vojta with empty divisor. Over a fixed number field the number of simple semistable abelian varieties of bounded dimension with exactly the prescribed bad support is uniformly bounded up to isomorphism. Over the rationals this bounds the number of weight-two newforms of trivial character and bounded coefficient degree at each squarefree level. [Paper](iii/exact-support/support.pdf) · [Source](iii/exact-support/support.tex) · [Scope and checks](iii/exact-support/)

**Ramification and integral Mumford–Tate groups.** In bounded dimension and degree, sufficient ramification of a high marked Siegel point forces a uniform subgroup on one normal factor at any prescribed finite set of primes. Separately, assuming bounded-degree Vojta with empty boundary, the full groups occupy finitely many integral positions and the endomorphism trace discriminants are bounded. [Paper](iii/ramification/ramification.pdf) · [Source](iii/ramification/ramification.tex) · [Hypotheses and checks](iii/ramification/)

**Sharp multiplicity bounds for elliptic conductors.** Assuming the stated rational-point cases of truncated Vojta, squarefree conductors have bounded multiplicity over each fixed number field $k$. For a prescribed conductor with $a$ additive primes the bound is $O_k(5^a)$, or $O_k(2^a)$ away from $j=0,1728$. The matching lower constructions are unconditional. [Paper](iii/elliptic-conductors/conductors.pdf) · [Source](iii/elliptic-conductors/conductors.tex) · [Proof guide and Lean scope](iii/elliptic-conductors/)

**Torsion growth and Brauer groups of K3 surfaces.** Fix a projective K3 surface over a field finitely generated over the rationals. The maximum size of the Brauer group modulo constants in relative degree at most $D$ has order $D^{2/(n-1)}$ for totally real endomorphisms and $D^{2/n}(\log\log D)^{1/n}$ for CM. Here $n$ is the dimension of transcendental cohomology over its Hodge endomorphism field. The bounds allow all forms. [Paper](iii/brauer-growth/growth.pdf) · [Source](iii/brauer-growth/growth.tex) · [Proof guide and Lean scope](iii/brauer-growth/)

**Specialization in degrees $d\ge2$.** The Pisot units also give points on curves that eventually preserve the full joint image at any **fixed finite set of primes**, simultaneously at all depths. [Corollary 2](iii/pisot/pisot.pdf#page=4) · [Source](iii/pisot/pisot.tex) · [Exact checks](iii/pisot/check.py)

**Simultaneous adelic specialization.** With the second sequence, the conclusion for abelian schemes is equality of the joint image at **all primes at once** over the point field. The starting degree depends on the scheme. [Theorem 2](iii/adelic-pisot/adelic-pisot.pdf) · [Source](iii/adelic-pisot/adelic-pisot.tex) · [Construction](iii/adelic-pisot/units.py) · [Lean scope](iii/adelic-pisot/lean/)

**From Bombieri–Lang to Coleman's conjecture.** Assuming weak Bombieri–Lang over number fields, the paper derives finiteness of endomorphism rings in bounded dimension and field degree, with consequences for integral Tate maps and Frey–Mazur. [Paper](../notes/abelian-varieties/coleman/coleman.pdf) · [Source](../notes/abelian-varieties/coleman/coleman.tex) · [Formal scope](../notes/abelian-varieties/verification/)

**Effective uniformity.** An algorithm for non-density on positive-dimensional smooth projective geometrically integral varieties of general type over the rationals would make the multiplier in the Coleman paper computable. [Supplement](../notes/abelian-varieties/uniformity/uniformity.pdf) · [Source](../notes/abelian-varieties/uniformity/uniformity.tex) · [Checks](../notes/abelian-varieties/CHECKS.md#effective-uniformity)

**Adelic uniformity for abelian surfaces.** Under the uniform trace-discriminant bound (D), the image over the endomorphism field has bounded index in the integral Mumford–Tate group in bounded field degree. This concerns varying surfaces. [Paper](../notes/abelian-varieties/surfaces/surfaces.pdf) · [Source](../notes/abelian-varieties/surfaces/surfaces.tex) · [Hypotheses and evidence](../notes/abelian-varieties/)

## IV. Algebraic Cycles

**Integral tropical Hodge classes.** On every real translation torus the real eigenwave kernel on integral diagonal homology is represented exactly by balanced cycles with signed integer weights. On the compact matroidal manifolds of §6 the cycle image is saturated. The general projective application uses (CP). Every polarized tropical abelian variety of positive dimension embeds as an integral direct factor of a graph Jacobian at every sufficiently large polarization multiplier. [Paper](iv/integral-tropical/integral.pdf) · [Source](iv/integral-tropical/integral.tex) · [Proof guide and checks](iv/integral-tropical/)

**Weil classes for the Eisenstein field.** The rational Weil plane is algebraic on every complex split eightfold of Weil type for $K=\mathbb Q(\sqrt{-3})$ and every sixfold of Weil type for $K$, of any discriminant. If the rational endomorphism algebra is exactly $K$, all rational Hodge classes on all self-powers are algebraic. [Paper](iv/eisenstein/jet.pdf) · [Source](iv/eisenstein/jet.tex) · [Further hypotheses and checks](iv/eisenstein/)

**Simply connected varieties and algebraic correspondences.** Except for the Picard and dual Picard pieces, the rational Chow motive of a smooth connected projective complex variety of dimension $n\ge 2$ splits off that of a simply connected variety of the same dimension with ample canonical bundle. This reduces the rational Hodge conjecture in each dimension to these targets. [Paper](iv/simply-connected/simply.pdf) · [Source](iv/simply-connected/simply.tex) · [Proof guide](iv/simply-connected/)

**Two reductions and the integral cycle map.** A ninefold with nine independent obstructions to integral algebraicity has three geometric double covers. Two eliminate all obstructions and the third has fifteen. The paper computes both maps on defects for an infinite family. [Paper](iv/two-reductions/exact.pdf) · [Source](iv/two-reductions/exact.tex) · [Proof guide and checks](iv/two-reductions/)

**Integral descent.** Rational combinations of complex algebraic cycles represent all degree-four rational cohomology classes on these ninefolds. Modulo torsion, the quotient of integral cohomology by cycle classes has exponent two and unbounded rank. [Paper](iv/ninefold/ninefold.pdf) · [Source](iv/ninefold/ninefold.tex) · [Checks](iv/ninefold/check.py)

**Exact orders in Chow groups.** Can a cycle have finite order at a point where its normal function has a discrete Betti fiber? The answer is yes, even over a rational base. The example concerns algebraic points in [Question 7.2 of Gao and Zhang, version 2](https://arxiv.org/pdf/2601.11805v2#page=22). [Paper](iv/betti-torsion/torsion.pdf) · [Source](iv/betti-torsion/torsion.tex) · [Checks](iv/betti-torsion/check.py)

[All earlier papers and the supplement](../notes/abelian-varieties/) · [Other notes](../README.md#notes) · [Credits and dates](history.md)
