# Low-degree points on Fermat curves

**[Minimum degree through 10,000](exponent-logarithms/ten-thousand.md).** The computer-assisted proof drafts now cover all 1,225 prime exponents $11\le p<10000$. The predicted minimum is $p-5$ for $p\equiv5\bmod6$ and $p-7$ for $p\equiv1\bmod6$. They also classify all points through degree $p-1$. The proof needs independent review and the result for arbitrary primes remains open.

**[Permutation symmetry at bounded irregularity](exponent-logarithms/fixed-irregularity.md).** For any fixed $r$, the proof draft gives full permutation symmetry of noncuspidal reductions through degree $p-1$ at all sufficiently large primes having at most $r$ irregular pairs. The threshold is computable in principle. The argument uses a [classification of sequences fixed by binomial inversion](exponent-logarithms/binomial-rank.md) with finite-dimensional span under multiplicative translations. Controlling the multiplicities between different orbits and lifting to characteristic zero remain separate steps.

**[A lower bound for the number of cyclotomic terms](exponent-logarithms/sparse-units.md).** For a permutation-invariant measure satisfying the unit equations, any solution beyond the line and sixth-root controls needs at least $c\sqrt{\log p/\log\log p}$ terms of the form $c_i a_i^s$ in its unit coordinates. This applies to arbitrary indices and includes irregular primes. A direct test through 10,000 also excludes any solution supported on the four control indices and two additional indices. The case of many terms remains open.

The [simultaneous dilation test](exponent-logarithms/unit-dilation.md) handles growing sets of unit indices. In particular it proves the same two-control conclusion for all indices up to $\lfloor\sqrt{p/2}\rfloor$ used together, and for certain sets of large indices with small multiples modulo $p$.

**[Symmetry and uniqueness past halfway](exponent-logarithms/saddle-reflection.md).** For each fixed $C$, at all sufficiently large regular primes the proof draft gives uniqueness of rational effective divisors with given reduction and permutation symmetry of closed points through degree $(p-1)/2+C$. There is no bound on cluster sizes. The proof uses a reflection identity, continuation along $2$-adic discs, and Baker–Brumer. It leaves the existence of lifts of symmetric nonstandard reductions open.

**[A growing interval past halfway](exponent-logarithms/quarter-det.md).** At large regular primes the comparison with standard centers now reaches degree $(p-1)/2+C$ with $C$ growing on the order of $\sqrt{\log p/\log\log p}$. For any fixed $0<\alpha<1/3$ one can use $C=\lfloor p^\alpha\rfloor$ outside a set of density zero among all primes. This applies when every reduction is a cusp or a sixth root. A more general test allows other nodes with bounds on their multiplicities. The proof uses an exact determinant valuation and a [Lean proof of the perturbed Vandermonde factorization](exponent-logarithms/QuarterDet.lean). The general minimum remains open.

The [parity and irrationality argument](exponent-logarithms/parity-kernel.md) allows **any fixed bound** on multiplicities at nonstandard nodes outside the prime field, with no restriction at the sixth roots, cusps or prime-field nodes. For every fixed $C$ this gives uniqueness for the prescribed reduction and permutation symmetry of closed points through degree $(p-1)/2+C$ at all sufficiently large regular primes. The threshold is computable in principle.

**Uniform result at regular primes.** Write $g=(p-1)/2$. The [higher moment and reflection argument](exponent-logarithms/half-window.md) extends the [permutation comparison](exponent-logarithms/fourth-lift.md) to degree $\min(g+28,p-6)$ at regular primes $p\ge11$. In this range the Galois orbit contains every coordinate permutation. Any non-torsion point has degree divisible by six and an $S_3$ subgroup in its field automorphism group. The comparison with standard centers extends through $\min(g+80,p-6)$ for divisors with only standard reductions. For every rational line except $X+Y+Z=0$, the [section remaining after removing rational cusps](exponent-logarithms/orbit-lift.md#every-rational-line-other-than-the-distinguished-one) is empty or irreducible. The shorter proof of the first three equations uses [first descent](exponent-logarithms/first-descent.md). These arguments require independent review.

The [local degree test](exponent-logarithms/local-degrees.md) applies through degree $p-2$ for regular $p\equiv1\bmod6$. For example if there are at most two places above $p$, a point outside the standard list requires exactly two places with equal local degrees and both residue degrees divisible by three. The same test works for $p\equiv5\bmod6$ under the stated bound on the contribution of places with even residue degree.

The [sixth-root test](exponent-logarithms/edge-gcd.md) and [odd derivative argument](exponent-logarithms/cusp-parity.md) exclude nonstandard points over fields of degree $d\le p-2$ with one place above a regular $p$ if $p\le48016$ or $d\le32009$. The [rotated pole argument](exponent-logarithms/rotated-poles.md) shows that for $p\le64058$ or $d\le48055$, a nonstandard point requires ramification divisible by three and even residue degree. For $p-16003<d\le p-2$, a nonstandard point generating a one-place field would have even degree and local coordinate order of index divisible by $p^{d/2-1}$.

The [comparison of rational lifts](exponent-logarithms/first-cut.md) gives uniqueness for a prescribed reduction through degree $9p/10$ at regular primes if no node outside the prime field occurs more than $\sqrt p/100$ times. If $K$ conjugates reduce to cusps, the same multiplicity bound forces permutation symmetry for $d+K/2\le9p/10$. For every fixed $\delta>0$ the proportion $9/10$ can be replaced by $1-\delta$ for sufficiently large $p$, with the multiplicity constant depending on $\delta$. A separate cubic inequality treats small multiplicities, with uniqueness through degree $p-6$ when all these multiplicities are at most seven.

The [concentration argument](exponent-logarithms/concentration.md) gives a test through degree $13p/20$ at regular primes. If the Galois orbit misses a coordinate permutation then more than $3p/100$ conjugates reduce to a set of at most $7\sqrt p/12$ nodes outside the prime field. The maximum multiplicity outside the prime field must exceed $\sqrt p/7$, or $\sqrt p/4$ through degree $5p/8$.

The [line calculation](exponent-logarithms/line-jets.md) excludes logarithm digits given by arbitrary jets through order four along the entire reduction line at regular primes from 17. This excludes a space of dimension $5p-20$ except for zero. Through order three the first four zero moments suffice. The [higher equations](exponent-logarithms/jet-minors.md) extend this to order seven for all 721 regular primes from 41 through 9973, using a determinant of size three.

The [one-cusp calculation](exponent-logarithms/cusp-jets.md) gives logarithm constraints through odd index $p-5-O(p^{2/3})$ at regular primes. It excludes a triangular space of logarithm digits of dimension $d(d+1)/2$ for $3d\le p+4$ at regular primes from 17. This supplies part of the totally ramified argument without testing slopes.

The [Hecke calculation](exponent-logarithms/hecke.md) gives a uniform rank criterion for the enlarged auxiliary exterior system at every prime $p\ge11$. It has full column rank at even $8\le n\le p-3$ exactly when $p\nmid B_n$. The [divided polynomial](exponent-logarithms/period-regulator.md) computes the corresponding arithmetic rows modulo $p$ and eliminates the explicit Bernoulli products in the long pairs. The [irregular cup-product test](exponent-logarithms/cup.md) detects nonzero symbols at all 631 irregular pairs below 10000, subject to review of the comparison and calculations. A [two-operator calculation](exponent-logarithms/two-operators.md) recovers all 6,448 arithmetic rows and 631 depth values used below. The rank of the arithmetic system on arbitrary orbits remains open.

**Degree $p-1$.** A [pencil argument](exponent-logarithms/pencil.md) gives a proof draft at all 1,225 prime exponents from 11 through 9973. Every closed point of degree exactly $p-1$ is the intersection with a rational line through a rational cusp after removing the cusp. This includes a separate test at total ramification. The arithmetic and analytic steps require independent review.

The [ramified slope argument](exponent-logarithms/slope-moments.md) strengthens the triple-root test in the single-cusp case. At regular primes, outside [at most 91 offsets](exponent-logarithms/slope-count.md), a surviving unit slope would force a root of multiplicity at least eleven in a related polynomial. The unbounded case remains open.

**Classification through degree $p-2$.** The [lifting argument](exponent-logarithms/rigidity.md) and [enlarged matrix tests](exponent-logarithms/rigidity.md#using-the-degree-p--1-tests) give a proof draft for all 1,225 primes from 11 through 9973. The only closed points in this range are the three rational cusps, the pair of sixth roots and one further closed point on $X+Y+Z=0$, of degree $p-5$ or $p-7$ according as $p$ is five or one modulo six. The [arithmetic tests](exponent-logarithms/arithmetic.md) alone give irreducibility of that residual intersection at all 1,225 primes from 11 through 9973. The geometric and arithmetic arguments and the computations need independent review. The general case remains open.

**Minimum degree.** The proof drafts give the predicted minimum $D(p)=p-5$ for $p\equiv5\pmod6$ and $D(p)=p-7$ for $p\equiv1\pmod6$ at **all 1,225 primes from 11 through 9973**. The [finite difference calculation](exponent-logarithms/nested.md) handles the nonsplit standard disks through 5000. The [49 cases above 601 through 997](exponent-logarithms/thousand.md) use the fourth or eighth kernel. The [sixth and eighth descent](exponent-logarithms/higher.md#finite-results) previously added 26 cases. At 311 a fourth congruence rules out the last possible pattern of specialization multiplicities. [Lean verifies the finite bounds](exponent-logarithms/HigherCertificates.lean) given the reduced matrices. The arithmetic geometry, the weight calculations and the rank tests require independent verification. The general minimum remains open.

The [weighted regulator calculation](exponent-logarithms/weighted.md) gives a smaller system for each moment equation. At all 1,061 primes between 1000 and 10000 the nonstandard reductions of any point of degree at most $p-2$ are either empty or the full nonstandard part of the distinguished line.

The [finite logarithm estimate](exponent-logarithms/sparse-logs.md) proves that a nonzero permutation-invariant difference of reductions of mass zero must have at least $c\log\log p$ nonzero moments for sufficiently large $p$. It also eliminates the alternating part of the reduction through degree $p-1$ if the irregularity is at most $c'\log\log p$, for positive absolute constants. The standard representation remains a separate obstruction.

The [dilation and multiplicativity argument](exponent-logarithms/two-dilations.md), together with the [short-index recurrence](exponent-logarithms/two-indices.md), gives a proof draft of permutation symmetry of the noncuspidal reductions through degree $p-1$ for **every prime of irregularity two**. This removes the restriction on the smaller index. A separate bound in the same argument limits the number of cusp reductions in a potential failure of symmetry for any number of irregular indices.

The [interval of roots argument](exponent-logarithms/sparse-interval.md) gives permutation symmetry when all missing indices lie far enough above the midpoint. With two missing indices a gap greater than $\sqrt p$ suffices. For any fixed number of indices the required gap is sublinear in $p$.

The [harmonic sum argument](exponent-logarithms/period-shift.md) gives permutation symmetry through degree $p-1$ when every missing odd character index $a$ satisfies $a\le J$ or $p-1-a\le B$ with $2B+3J(J+1)\le(p-1)/2$. This permits a growing number of missing indices.

The [permutation symmetry computation](exponent-logarithms/irregular-table.md) treats all primes $11\le p<2^{31}$ through degree $p-1$. It checks 41,346,444 irregular primes using the Hart–Harvey–Ong table. Permutation symmetry of the reductions is one necessary condition for low-degree points. The coverage of the exact minimum remains as above.

The [single irregular index argument](exponent-logarithms/irregular-index.md) extends permutation symmetry of the noncuspidal reduction through degree $p-1$ to all primes of index of irregularity one. The result is independent of the height hypotheses.

The [rational function argument](exponent-logarithms/poles.md) removes the standard-disk rank hypotheses at every regular $p\equiv1\bmod6$. At regular $p\equiv5\bmod6$ the [two-end calculation](exponent-logarithms/edges.md) gives this conclusion when each sixth-root cluster has at most **18 points**, and under a separate degree inequality for larger clusters. The [integer residue calculation](exponent-logarithms/residual.md) gives a separate uniform range of **85 points** at each sixth root when the second largest cusp count is at most 170. These results address the standard disks only.

The remaining 89 primes through 997 comprise the following groups.

- [17 irregular cases](exponent-logarithms/irregular-four.md#finite-results) use a bound on the increase of depth under localization.
- The [fourth descent](exponent-logarithms/ninth.md#finite-results) uses cyclic and Coleman dilogarithms. It adds 25 cases and gives an independent test at 61. [Lean verifies the two-congruence implications](exponent-logarithms/NinthCertificates.lean) given the block data.
- [38 primes](exponent-logarithms/residue-test.md#finite-results) use a single weighted congruence. [Lean checks](exponent-logarithms/OrbitCertificates.lean) the bounds given the input lists.
- The earlier cases are 11, 13, 17, 19, 23, 29, 31, 37 and [61](exponent-logarithms/sixty-one.md).

The [first irregular exponent](exponent-logarithms/thirty-seven.md) and [second descent](exponent-logarithms/six.md) give computer-assisted proof drafts of **$D(37)=30$ and $D(127)=120$**. At 37 a known rational class measures a possible discrepancy between global and local divisibility. At 127 the second descent supplies another constraint for proving permutation symmetry. Independent review remains necessary.

The [degree-ten obstruction](exponent-logarithms/seventy-one.md) gives a computer-assisted proof draft of **$D(71)=66$**. The [fourth logarithm condition](exponent-logarithms/fourth.md) also extends the permutation result to 107. The analytic arguments and finite calculations have separate verification requirements.

The [powered ratio test](exponent-logarithms/forty-seven.md) gives a proof draft of **$D(47)=42$** using the exponent-prime calculation and reductions at 2 and 283.

The [permutation and power-residue argument](exponent-logarithms/permutation-descent.md) gives computer-assisted proof drafts of **$D(31)=24$, $D(41)=36$, $D(43)=36$, $D(53)=48$, $D(73)=66$ and $D(89)=84$**. At these exponents, some proper subsets of the distinguished-line roots are stable under Frobenius and permutations modulo $p$. The second-prime tests exclude every such specialization in degrees below the proposed minima. Independent review of the argument remains important.

The [exponent-prime logarithm calculation](exponent-logarithms/) gives a computer-assisted proof draft of **$D(29)=24$, $D(139)=132$ and $D(181)=174$**. It uses simultaneous constraints from the cyclic quotients at the exponent prime. It also excludes nonstandard lifts of the five standard points in the indicated degree range at nineteen other regular primes. These arguments require independent review. The finite rank checks and selected Lean lemmas have separate replay instructions.

A [uniform division-field argument](sextic-points/good-prime-depth.md#a-common-division-field-at-every-regular-exponent) gives simultaneous threefold divisibility on all cyclic factors at primes of even residue degree for regular exponents $p\ge11$. At 29 two Hermitian-prime computations locate the known rational classes at depth four.

A [conditional finite search at each prime](effective-enumeration.md) gives a height bound and an exact polynomial test through degree $p-2$. The [general plane-curve argument](plane-curve-enumeration.md) gives an algorithm in the full Debarre–Klassen finiteness range for smooth plane curves over $\mathbb Q$ of degree $n\ge7$, assuming the supplied fixed-degree $abc$ inequality. At $n\ge10$ it also gives a finite search at degree $n-1$ outside rational-point pencils. The global arguments are proof drafts. The coefficient search at exponent 29 has only been run in small boxes.

For each prime exponent, the question is the least field degree of a nonzero solution of the Fermat equation with at least one coordinate of infinite multiplicative order. A [proof using the supplied radical-slope-one inequality](mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve) gives the predicted formula for all sufficiently large primes, subject to verification of the global height and discriminant arguments. With both supplied inequalities the [revised explicit cutoff](conic-exclusion/critical-cutoff.md) confines every possible exception to primes below $2^{2^{327690}}$. The exception list remains open.

The [local discriminant formula](conic-exclusion/critical-clusters.md) counts colliding critical points with multiplicity, including at wild primes. [Lean](conic-exclusion/PlaneTrace.lean) also checks the Jacobian upper bound on the different for a pair of integral generators.

An [interpolation determinant](conic-exclusion/critical-interpolation.md) gives an independent proof draft of the critical-height estimate on moving curves of bounded degree. A [two-sided height estimate for individual lifts](conic-exclusion/heights-of-lifts.md) applies even when both the equation and the chosen branch vary. The [diagonal calculation](conic-exclusion/diagonal-critical-heights.md) gives explicit degrees for signed diagonal powers, and a [rational-function calculation](conic-exclusion/ratio-sampling.md) treats curves with a power of one coordinate prescribed by the ratio of coordinates.

The two uniform targets are distinct. Klassen and Tzermias ask whether every point through degree $p-2$ lies on $X+Y=Z$ in the model $X^p+Y^p=Z^p$. Mirimanoff asks whether the residual polynomial on that line is irreducible. A proof of both determines every low-degree orbit and the minimum. The [Lean proof on the distinguished line](mirimanoff/ResidualFactor.lean) gives eventual Mirimanoff irreducibility and the exact minimal field degree on that line from the supplied relative $abc$ statement. The whole-curve extension also needs a lower bound for the discriminants of the actual residue fields uniform in the auxiliary curve. The [1997 conjecture, §5](https://bibliotekanauki.pl/articles/1390838.pdf#page=8) and [the polynomial problem](https://doi.org/10.1017/S1446788712000195) give the original formulations.

- [An exact conic intersection for every prime exponent](conic-exclusion/fixed-symmetric-conic.md) gives a single nonstandard orbit of degree $2p-4$ or $2p-2$ on $(X+Y+Z)^2=6(XY+YZ+ZX)$, unconditionally. For the [moving symmetric pencil](conic-exclusion/symmetric-pencil.md) the degree at the osculating parameter is $2p-10$ for $p\equiv5\pmod6$. The local decomposition gives exact field-discriminant valuations.
- [A uniform exclusion for moving symmetric conics](conic-exclusion/moving-symmetric-conics.md) treats every integer parameter $|b|\le p^{6/5}$ simultaneously for sufficiently large primes, including parameters in the exceptional residue class. The proof uses five digits of a rational invariant and has an effective height threshold independent of the supplied inequalities.
- [Plane curves reducing to lines](conic-exclusion/line-arrangements.md) have total intersection degree at most $2e$ in point fields of degree at most $p-2$, for auxiliary degree $e\le(p+1)/2$ and the stated four component exclusions. For rational lines the bound improves to $e$ and allows repeated components.
- At 29 a [degree-16 point on a cubic](twentynine/plane-equations.md) would specialize entirely to the same cusp at 2, 29 and 59 under the odd-class-number hypothesis. Outside these three binary disks the least plane-equation degree is four.
- [Fields of definition of all bitangents](line-irreducibility/bitangent-degrees.md) gives a formula for the degrees and multiplicities of all non-torsion torus nodes of every prime-to-exponent coordinate power image. For a non-torsion point of degree below $p-1$, raising both coordinates to the same positive power preserves its field. The bitangent spectrum and the whole-curve minimum are distinct questions.
- [Torus translates and tangencies](conic-exclusion/torus-contacts.md) excludes every point degree $e<d<p-1$ on a rationally irreducible curve of degree $e$ with collinear Newton support. For fixed $e\ge2$ and sufficiently large primes it also bounds the total number of distinct smooth torus tangencies on every rationally irreducible degree-$e$ curve by $e^2$. Both bounds are unconditional proof drafts.
- [Exact field discriminants of rational line sections](line-irreducibility/line-ramification.md) computes the local exponent at $p$ itself and at every prime away from $2p(p-1)$, including coefficient primes and simultaneous critical residues. The certificate compares the formula with maximal orders for 1300 section-prime pairs and additional examples.
- [Conics through two cusps](conic-exclusion/two-cusp-conics.md) have a single residual orbit of degree $2p-4$ for every prime $p\ge5$ in a moving family that includes the unit circle. Lean proves the unconditional field-degree theorem for the specified fibers. A manuscript argument gives density-one irreducibility across all rational parameters and a necessary denominator condition for any smaller orbit.
- A [discriminant bound for two or more orbits](mirimanoff/dominant-factor.md#a-sufficient-discriminant-bound-independent-of-the-auxiliary-degree) makes the required accuracy independent of the degree of the auxiliary curve. For a coarse discriminant coefficient $B\ge2$, a split can contribute at most $1-2/B+2/B^2$ of the normalized field discriminant asymptotically. Lean checks the finite height and degree inequalities used in this deduction.
- [Critical values and actual field discriminants](conic-exclusion/contact-discriminant.md#counting-primes-of-the-actual-critical-fields) proves in Lean that the full norms of selected primes of distinct critical fields divide the product of the section-field discriminants. A finite height bound follows from the supplied all-fields inequality for integral critical values.
- [Discriminants of actual Fermat point fields](conic-exclusion/contact-discriminant.md) gives an exponential lower bound for the largest root discriminant on the line, assuming the supplied relative $abc$ proposition. The local ramification certificate also applies to a plane intersection at primes dividing the index of the coordinate order.
- [A determinant proof on the distinguished line](mirimanoff/line-determinant.md) compares the discriminants of the actual orbit fields with the heights of their conjugates. Lean excludes two distinct nonstandard factors, proves the exact multiplicities of the standard factors, and produces a field attaining the remaining degree.
- [A Lean theorem for actual number fields on the Fermat line](mirimanoff/LineUnitDegree.lean) proves that for each $c<1/4$, every nonstandard point on the line has degree at least $1+cp$ for all sufficiently large primes. The sole arithmetic hypothesis is the supplied relative $abc$ proposition. The proof constructs both units from the equation and handles arbitrary containing fields. [Reproduction](mirimanoff/line-index.md#reproduction-and-scope-of-the-checks)
- [Which critical points can support a rational split?](mirimanoff/critical-quotient.md) gives an unconditional necessary condition on the line. A hypothetical split must draw contributions from orders containing at least half the roots of unity asymptotically. At least one third must belong to orders carrying the explicit minimum local contribution in (7), up to a vanishing proportion. The integral quotient measures collisions at each prime. [Lean proofs](mirimanoff/CriticalQuotient.lean) · [Exact calculations](mirimanoff/critical_quotient.py)
- [Plane equations in the five standard disks](conic-exclusion/standard-contact.md) shows that a conic carrying a point of degree 11 through 23 at exponent 29 must reduce with a cusp tangent component. Under the odd-class-number descent, a hypothetical degree-12 orbit lies on a unique rational cubic and a hypothetical degree-19 orbit first admits a plane equation in degree five.
- [Powers of a cusp tangent](conic-exclusion/tangent-powers.md) gives an unconditional divisibility for the degree of every point on a family of moving auxiliary curves. It combines coefficient primes to prove irreducibility of entire sections, including a degree-58 example that splits at both coefficient primes.
- [Degree gaps at the exponent prime](conic-exclusion/conic-degree-gap.md) excludes degrees 11 through 26 on every rational conic with smooth reduction at 29. Only the reduction $(X+Y+Z)^2=6(XY+YZ+ZX)$ can allow any degree from 5 through 26, and the only local possibilities in that interval are 6, 8 and 10. The proof also gives uniform gaps at other exponents and on smooth higher-degree plane curves. It uses no conjectural height inequality.
- [Quadratic graphs](conic-exclusion/quadratic-graphs.md) gives a direct conditional discriminant asymptotic and an exact degree formula for the unique non-torsion orbit on all positive-Mahler-measure rational quadratic graphs at sufficiently large primes. The [tangency certificate](conic-exclusion/graph-tangencies.md) proves squarefreeness away from the rational double cusp for every prime exponent $p\ge11$ at leading coefficient $\pm1$. For arbitrary rational leading coefficient there are at most two distinct tangencies at $p\ge29$.
- [Lines through a rational cusp](line-irreducibility/local-lines.md#lines-through-a-rational-cusp-at-the-exponent-prime) have a single residual orbit of degree $p-1$ for the entire family $b(Y-Z)=aX$ whenever $p$ divides neither $a$ nor $a+b$. This Lean theorem is unconditional and allows the coefficients to vary with the prime.
- [A limit on local tests for quadratic points](line-irreducibility/local-lines.md) constructs rational lines with a quadratic factor over every prescribed completion and a single global point of degree $p$. For exponents congruent to five modulo six, one line can pass every prime through a specified bound simultaneously across the exponents.
- [Coordinate symmetry at irregular exponents](cyclotomic-reduction/irregular-symmetry.md) extends the specialization theorem through degree $p-1$ for all prime exponents through 1013, and through degree $\min(64,p-1)$ for all prime exponents below $2^{31}$. With a nonstandard reduction the exact minima are 30, 60 and 288 at exponents 37, 67 and 293. The proof also gives a degree range in terms of the index of irregularity for primes of any size.
- [The global index of the Fermat line order](mirimanoff/line-index.md) computes the complete index at 75 prime exponents, and bounds it uniformly from the supplied cyclotomic height inequalities. An [unconditional extension to polynomial graphs](mirimanoff/line-index.md#a-bounded-degree-test-for-the-exceptional-primes-of-a-moving-graph) controls the total error in extracting field discriminants from integer matrices uniformly in the coefficients. On the line the resulting conditional estimate gives the leading term of the log discriminant of the largest point field on the line. [Lean proof of the integral generator estimate](mirimanoff/LineIndex.lean)
- [Field discriminants on the Fermat line](mirimanoff/critical-index.md) and the [Newton polygons at primes dividing $6(p-1)$](mirimanoff/order-primes.md) give the local field factors and maximal-order index at every finite prime. A rational factorization would require at least two distinct common residue primes $q\gg p^{1/3}(\log p)^{1/12}$ for all sufficiently large $p$. The [torsion-depth certificate](mirimanoff/critical-index.md#a-finite-certificate-for-all-torsion-orders-at-primes-below-2000) proves local maximality at the exponent for $11\le p<2000$. On the whole curve the [critical-embedding argument](conic-exclusion/finite-threshold.md#counting-critical-embeddings-without-constructing-a-hensel-lift) proves the multiplicities used in the lower field-discriminant estimate, with the Jacobian and uniqueness of lifts checked in Lean.
- [Explicit equations for every symmetric power of a Fermat curve](symmetric-equations/) give degree-$p$ equations for divisors of arbitrary degree in characteristic zero. In degrees through $p-2$ the supplied projective hyperbolic height bound gives a common coefficient box $3^{\operatorname{ack}(21,p^2+7)}$ and a univariate search. Independent [local height estimates](symmetric-equations/local-heights.md) force every primitive signed-ratio polynomial of a quadratic point to have height at least $10^{45}$ at exponent 29 and $10^{255885}$ at 65537. At 29 the residual intersection with the fifth-order contact conic is a single degree-48 point. An [infinite family of smooth conics approaching a double line](symmetric-equations/local-heights.md#an-infinite-family-approaching-a-double-line-at-29) has one residual point of degree 54 at the same exponent.
- [Reduction at every regular exponent throughout degrees up to $p-1$](cyclotomic-reduction/exponent-orbits.md) proves permutation invariance of the noncuspidal part. Among points with some reduction outside the five standard points, the exact minima are 24 at exponent 29, 132 at 139, and 174 at 181. The points in the standard residue disks remain to be classified.
- A [cyclotomic character at a second prime](cyclotomic-reduction/cusp-character.md) recovers cusp multiplicity differences for rational torus divisors through degree $p-2$ at every regular exponent. At 29 it removes three further degree-16 binary disks and leaves at most three compatible reductions at the exponent prime per disk.
- [Matching ordered reductions at two primes](twentynine/ordered-specialization.md) gives an unconditional two-prime criterion at regular exponents, including degrees through 29 at exponent 89. At exponent 29, degrees 16, 18 and 19 also have identical standard reductions at 29 and 59 under the odd class-number assumption. In degree 19 only three multiplicity patterns are possible, and all three primitive coordinate-ratio polynomials would have height above $10^{93}$.
- [How large must the coefficients be to split a Fermat line section?](mirimanoff/moving-coefficients.md) gives a conditional exponential lower bound for all sufficiently large integer exponents and three varying coefficients, from the supplied radical-slope-one inequality. It would give eventual irreducibility of the classical polynomials $E_n,S_n,T_n$. The global height and discriminant arguments await independent review. [Lean algebra](mirimanoff/MovingCoefficients.lean) · [Finite local tests](mirimanoff/moving_critical.py)
- [Degree 19 at exponent 29](twentynine/degree-nineteen.md) reduces 1,048,575 residue divisors to one possible disk under the odd class-number hypothesis. A degree-19 point would force rational rank at least four on each of four cyclic Jacobians and at least 99 on the Fermat Jacobian. It would also [exclude degree six and allow at most one degree-twelve point](twentynine/degree-nineteen-compatibility.md). Degree 18 reduces to a power equation over a field of degree nine under the same hypothesis.
- [Exact sextic points at eleven and thirteen](sextic-points/) identifies a single degree-six closed point at each exponent, unconditionally, in a computer-assisted proof draft. At eleven this gives six geometric points against the published upper bound of 84. At 29 the [rank obstruction](sextic-points/rank29.md) gives at most five rational permutation orbits, including the two standard ones. For three explicit Jacobians, [a single nonzero central derivative](sextic-points/rank29.md#from-one-nonzero-derivative-to-rational-rank-one) would give rational rank one and exclude degrees six and twelve under the stated odd class-number hypothesis. The analytic certificate gives each derivative under its own Jacobi-sum GRH.
- [Heights of Fermat intersections and critical points](conic-exclusion/critical-height.md) gives unconditional proof drafts for two height sums, with an additive error logarithmic in the exponent and coefficient size at fixed auxiliary degree. The [exact resultant content](conic-exclusion/fermat-resultant.md) identifies the finite-place correction on the Fermat section itself.
- [Degree 17 at exponent 29](twentynine/closed-disks.md) excludes closed points of degree 17 on the whole curve under the stated odd class-number hypothesis. A degree-16 point would have a coordinate swap as a field automorphism and would descend to degree eight on the permutation quotient. A [two-prime descent](twentynine/octic-descent.md) forces its octic parameter to have primitive coefficient height greater than $3^{29}$ and identical root multiplicities at 29 and 59.
- [All line points through degree 29](mirimanoff/small-factors.md) classifies every residual point of degree 6, 12, 18 or 24 on the distinguished line across all prime exponents. At every prime from 37 onward, every residual point on that line has degree at least 30. The [Newton polygons](mirimanoff/invariant-newton.md) determine the possible factor norms at every exponent congruent to one modulo six. These results are unconditional computer-assisted proof drafts.
- [A lower bound on every factor resultant](mirimanoff/factor-resultant.md) shows unconditionally that any rational split on the distinguished line must have a common residue root at a prime growing with the smaller factor's degree. The [Wendt valuation formula](mirimanoff/wendt-valuations.md) computes the exact growth at a prime dividing the root-of-unity order.
- [Odd critical valuations](conic-exclusion/odd-critical-values.md) gives the eventual whole-curve argument using the supplied slope-two inequality and a relative height bound in extensions of degree at most two. The stronger largest-orbit estimate at radical slope $101/100$ is $99/101$ of the total degree.
- [A dominant factor on the Fermat line](mirimanoff/dominant-factor.md) derives a factor of degree $p-o(p)$ from a restricted cyclotomic height inequality. A fixed height bound on complementary units then gives eventual irreducibility of the Cauchy–Liouville–Mirimanoff polynomial. Both inputs follow from the supplied radical-slope-one assertion. The same largest-factor estimate works for auxiliary curves of any fixed degree, giving the eventual minimum under the radical-slope-one hypothesis alone.
- [Real embeddings and the degree of a Fermat point](real-embeddings/fermat-real-degrees.pdf) gives a conditional quadratic lower bound when a fixed positive fraction of the embeddings are real, including totally real fields. An unconditional construction attains quadratic order for every fixed fraction below one. The argument extends to fixed diagonal coefficients and comparable odd exponents. The totally real upper bound remains open here. [Lean checks the section weights and orbit averaging](real-embeddings/SectionWeights.lean).
- [CM fields](#the-minimum-over-cm-fields) attain degree $p-1$ unconditionally in infinitely many linearly disjoint fields for each odd prime $p$. For $p\ge7$ this is the smallest degree attained by infinitely many points with CM residue field. The conditional classification would make it the absolute CM minimum for all sufficiently large $p$. The [denominator restrictions](#denominators-of-quadratic-points) also apply at individual exponents.
- [The least degree for fixed diagonal coefficients](diagonal/diagonal-degrees.pdf) gives five coefficient cases for the conditional large-prime minimum. In particular it gives $p-3$ for three nonzero powers in nonconstant arithmetic progression. The [reproduction instructions](diagonal/) cover five explicit families and the Lean algebra.
- [Gaps in field degrees above the minimum](spectrum/fermat-spectrum.pdf) gives a conditional proof draft for the entire set of degrees through $2p$ at large primes. At any fixed multiple of $p$, the possible degrees lie within a bounded distance below integer multiples of $p$. The [calculation and Lean checks](spectrum/) cover the predicted gap endpoints and their intersection multiplicities.
- [Eventual exact formula and the conic argument](conic-exclusion/fermat-conics.pdf) derives $D(p)=p-5$ for $p\equiv5\pmod6$ and $D(p)=p-7$ for $p\equiv1\pmod6$ for all sufficiently large primes. The proof uses the preceding drafts. A [finite specialization bound](conic-exclusion/#a-finite-error-bound-for-the-conic-specialization-step) gives a sharp-order replacement for the conic averaging limit and extends to arbitrary fixed bidegree. The [finite-threshold proof](conic-exclusion/finite-threshold.md) tracks the errors in both discriminant bounds. Independent verification is outstanding. [Lean checks selected identities and inequalities](conic-exclusion/ConicIdentities.lean). Lean also checks the [local Eisenstein criterion](conic-exclusion/CriticalDisk.lean) and [divisibility of the field discriminant](conic-exclusion/FieldDiscriminant.lean) by the contact orders at distinct closed points in an affine chart, constructing the corresponding field primes. The [intersection local ring proof](conic-exclusion/IntersectionLocalRing.lean) identifies the ramification index at any first-valuation disk with its special-fiber contact order. The [finite-field script](conic-exclusion/check_disks.py) exercises the two local lifting steps using SymPy.
- [The asymptotic minimum on the whole Fermat curve](asymptotic/fermat-asymptotic.pdf) derives $D(p)/p\to1$ from the two stated uniform number-field $abc$ inequalities. For all sufficiently large prime exponents, any non-torsion point off the distinguished line of degree at most $p-2$ would lie on a unique rationally defined conic.
- [Rational line sections](line-irreducibility/fermat-lines.pdf) derives eventual irreducibility of the residual Cauchy–Liouville–Mirimanoff polynomial, and of the non-torsion part on any rational line, from the same hypotheses. [Selected algebraic identities](line-irreducibility/CriticalValues.lean) are checked in Lean. The [local disk test](line-irreducibility/check_disks.py) checks the predicted discriminant divisibility for 20 explicit sections using SymPy.
- [Every rational line at all prime exponents from 11 through 59](line-irreducibility/fixed-primes.md) gives the exact line minimum and proves irreducibility of the moving line polynomial for every rational parameter other than $0,\pm1$. The eight exponents starting at 29 use the stated odd class-number hypothesis. The [finite certificate](line-irreducibility/check_sections.py) covers the remaining line sections through 59.
- [A congruence test for lines reducing to a cusp tangent](line-irreducibility/CuspTangent.lean) excludes $p(p-1)$ of the $p^2$ lifts modulo $p^2$ at each of the three tangent directions for every odd prime $p$. Each such line cuts out a single point of degree $p$. The [depth bound below](#a-depth-bound-for-lines-carrying-a-quadratic-point) restricts how close the line must be to a cusp tangent to carry a quadratic point.
- [The half-exponent bound](half/fermat-half.pdf) proves the intermediate two-factor alternative using only the slope-two hypothesis. [Lean checks the limiting inequalities and count](half/HeightBudget.lean). Run either Lean file with `lake env lean ../../<directory>/<file>.lean` from the pinned environment in `thirteen/lean`. The general height and ramification arguments are manuscript proofs pending independent review.
- [Quadratic points for every exponent congruent to five modulo six](twentynine/uniform-quadratic.md) gives a uniform proof under odd class number of $\mathbb Q(2^{1/p})$ and $p^2\nmid2^{p-1}-1$. Two explicit unit characters remove the binary restrictions. A third covers $p\equiv7\pmod{60}$ and further individual exponents. An [unconditional restriction modulo four](twentynine/uniform-quadratic.md#an-unconditional-restriction-modulo-four) holds in all six cusp disks at every prime and in the quadratic torus disk in 30 of the 32 reduced exponent classes modulo 120. The [cubic orbit calculation](twentynine/cubic-period.md) unconditionally forces every point over a cubic field inert at two to reduce to a rational cusp in 87 of 96 reduced exponent classes modulo 420. With the two descent hypotheses it excludes cubic points in fifty reduced residue classes modulo 420 and forces cyclic cubic fields in four remaining classes for $p\equiv5\pmod6$.
- [Minimum degree at least six in an exponent family](twentynine/quintic-period.md) classifies every rational effective divisor through degree five when $p\equiv11\pmod{120}$ and $p\not\equiv1\pmod7$, under the same two descent hypotheses. The proof combines a periodic character calculation with all 63 degree-five residue disks.
- [Binary criterion for quadratic points](twentynine/quadratic-digits.md) excludes all non-torsion quadratic points at exponents satisfying two binary parity conditions, $p\equiv5\pmod6$, and explicit class-number and non-Wieferich hypotheses. It uses the same two descent tests at every exponent.
- [Cyclotomic restriction on quadratic points](cyclotomic-reduction/) shows that both conjugates specialize to cusps, or to exactly the two cube-root points, at the exponent prime whenever at least two of three Bernoulli indices are regular. The criterion covers every prime exponent $11\le p<2^{31}$. This is a local restriction independent of $abc$ and GRH. For regular primes the permutation invariance off the cusps holds through degree $p-1$.
- [Integral modular invariants](twentynine/integral-modular-fibers.md) characterize the distinguished line on the rational and imaginary quadratic permutation quotients at every prime exponent from eleven onward. At 29, a degree-thirteen auxiliary polynomial gives a reduced modular denominator above $10^{4200}$ for every noncentral rational quotient point.
- [Cuspidal descent on the permutation quotient](twentynine/cuspidal-descent.md) shows that any additional rational quotient point at 29 has primitive height greater than $10^{662}$. At every regular exponent $p\ge11$, possible split denominator primes of a point in the cusp disk satisfy a test of relative density $p^{-(p-5)/2}$. The same note gives a Weil bound on the range of complete residue isolation at 29.
- [Higher degrees at individual exponents](twentynine/higher-divisors.md) gives a computer-assisted proof draft under odd class-number assumptions verified by Stoll under GRH. At exponents 29, 31, 37, 41, 43, 47, 53 and 59 the only possible non-torsion closed points through degree thirteen are permutation fibers of degree 6 or 12. The table gives the additional degrees covered for each exponent, including degrees 16 and 17 at 59. At 29 the [rank obstruction](sextic-points/rank29.md) bounds the number of rational permutation-quotient points by five. The [two local disks](twentynine/exponent-disks.md) exhaust the quotient over every quadratic extension of $\mathbb Q_{29}$. A [cyclotomic descent calculation](twentynine/cyclotomic-depth.md) restricts local divisibility on four factors and gives the dimension of the $p$-adic closure of the full Fermat Jacobian's rational points at every regular exponent. At 29 and 31 there is a point of exact degree 24. The [virtual-unit certificates](twentynine/expanded-primes.md) give the tests for the six exponents from 37 to 59.
- [Exponent twenty-three](twentythree/) gives a computer-assisted proof draft of $D(23)=18$. The genus-eleven quotient supplies two independent Mordell–Weil directions. The [certificate](twentythree/rank_sieve.py) tests every residue divisor through degree seventeen, including all 239,283 at degree seventeen. The higher-order tests treat the [missing thirteenth tangent coefficient](twentythree/special_disks.py) and the [two Frobenius orbits of primitive 23rd roots](twentythree/refined_moments.py). Reductions modulo 3 and 23 independently certify the degree of the line witness. Lean checks the quintic section identities.
- [Exponent nineteen](nineteen/fermat-nineteen-exact.pdf) gives a computer-assisted proof draft of $D(19)=12$ and classifies the rational effective divisors through degree eleven. The [certificate](nineteen/) uses the genus-three quotient, the degree-513 Hermitian cover in characteristic two, and the published ranks of two Fermat quotient Jacobians.
- [Exponent seventeen](seventeen/fermat-seventeen-exact.pdf) gives a computer-assisted proof draft of $D(17)=12$ and classifies the rational effective divisors through degree eleven. Its [replay instructions](seventeen/) cover the finite computations and the selected identities checked by Lean.
- [Exponent thirteen](thirteen/fermat-thirteen.pdf) gives a computer-assisted proof draft of minimum degree six. The [sextic-orbit calculation](thirteen/sextic-orbits.md) identifies sextic Galois groups as $S_3$ and excludes degree seven. The [quotient computation](sextic-points/) gives the unique sextic closed point. Its [certificate and Lean reproduction instructions](thirteen/) identify the parts checked by each tool. Independent mathematical review remains outstanding.
- [Integral points and the Mirimanoff line](mirimanoff/fermat-line.pdf) excludes all six possible exceptions in Tzermias's degree bound on the distinguished line and gives a growing unconditional degree bound for integral coordinates. [Lean checks the six finite residue tests](mirimanoff/Residues.lean). From the pinned environment in `thirteen/lean`, run `lake env lean ../../mirimanoff/Residues.lean`.
- [Degree reductions](degree-reductions.pdf) derives a lower asymptotic ratio of one quarter from the all-fields relative abc bound and gives unconditional restrictions for points on lines and low-degree auxiliary curves. The [line search](check_lines.py) uses python-flint.

## An explicit reduction for a moving rational line

Karapetyan and Hambardzumyan ask whether $K_{a,n}(T)=T^n+(1-T)^n+a^n$ is irreducible over $\mathbb Q$ for every $n>1$ and $a\in\mathbb Q\setminus\{0,\pm1\}$. In odd prime degree $p$ it parametrizes the affine part of the Fermat section $Z=a(X+Y)$ by $(T:1-T:a)$. The point at infinity $(1:-1:0)$ has multiplicity one, since $K_{a,p}$ has degree $p-1$. There is no affine cusp. At a torsion point the two coordinate ratios $T/a,(1-T)/a$ would be conjugate roots of unity: they sum to the nonzero real number $1/a$ and have absolute value one. Their sum is a rational algebraic integer in $[-2,2]$. This leaves $a=\pm1/2$ among the allowed parameters; then $T=1/2$ and $K_{a,p}(1/2)\ne0$. Thus the conditional rational-line draft gives irreducibility for all sufficiently large primes *uniformly in* $a$. The threshold and the global estimates in that draft still need verification. [Question 1.2 and Theorem 1.3](https://arxiv.org/html/2510.00020v4) · [Conditional line theorem](line-irreducibility/fermat-lines.pdf)

There is also an elementary unconditional test. Write $a=A/B$ in lowest terms with $B>0$. **If $p\nmid B(A+B)$ for an odd prime $p$, then $K_{a,p}$ is irreducible over $\mathbb Q$.** Indeed $F=B^p K_{a,p}$ has constant coefficient $A^p+B^p\equiv A+B\pmod p$, leading coefficient $pB^p$, and every intermediate coefficient divisible by $p$. The reverse polynomial is Eisenstein at $p$ over $\mathbb Q_p$. Consequently for a fixed $a$ it suffices to check the odd prime divisors of $B(A+B)$. Uniformly for $|A|,B\le H$, every odd prime $p>2H$ works. This part uses no $abc$ hypothesis.

One can narrow the remaining search further. For each $q\mid B$ put $h_q=v_q(B)$ and $m_q=ph_q+\mathbf 1_{q=p}$. At $q$ the constant term of $F$ is a unit, the leading term has valuation $m_q$, and the intermediate coefficients have valuation at least $m_q$. For $q=p$ this uses $p\mid\binom pi$ for $0<i<p$. The Newton polygon is a single segment, so every root has valuation $-m_q/(p-1)$. Taking the product of roots of a rational factor of degree $d$ gives $(p-1)\mid d m_q$ for every $q\mid B$. If a proper factor exists, some prime $\ell\mid(p-1)/\gcd(d,p-1)$ divides every $m_q$. In particular **every reducible specialization must satisfy one of the following conditions** for some prime $\ell\mid p-1$.

- $p\nmid B$, $p\mid A+B$, and $B$ is an $\ell$th power (including $B=1$).
- $p\mid B$ and $pB$ is an $\ell$th power.

A first moving family can also be settled inside the second exception. **If $p\equiv3\pmod4$, $a=A/p>0$, and $p\nmid A$, then $K_{a,p}$ is irreducible.** At $q=p$ the single-slope test gives $(p-1)\mid d(p+1)$, hence $(p-1)/2\mid d$. The only possible proper factors have odd degree $(p-1)/2$. But $K_{a,p}(1/2+s)>0$ for all real $s$: the expansion of $(1/2+s)^p+(1/2-s)^p$ contains only even powers, with strictly positive constant term and coefficients. A real polynomial of odd degree must have a real zero. This rules out both proposed factors. For example, the criterion proves irreducibility at $a=1/p$ for every prime $p\equiv3\pmod4$, including primes arbitrarily far beyond any fixed computation.

The two denominator conditions are necessary only. They describe where a uniform argument still has work to do, even though each fixed rational parameter has only finitely many exponents left to check.

Each PDF has a LaTeX source beside it.

## Denominators of quadratic points

**Over any totally real number field, an integral affine sum forces a cusp.**
Suppose $x^n+y^n=1$ for an odd integer $n\ge3$. At every real embedding,
$0<x+y<2$. For positivity use $x^n>(-y)^n$. For the upper bound,
two nonnegative coordinates are at most one and cannot both equal one.
If one coordinate is $-b<0$, the other is $(1+b^n)^{1/n}<1+b$.
If $x+y$ is an algebraic integer, every conjugate of $x+y-1$ has
absolute value less than one. Its norm forces $x+y=1$. A negative
coordinate is then impossible by the same strict inequality, and two
positive coordinates would give $x^n+y^n<x+y$. Thus $xy=0$.
[Lean proof](real-embeddings/IntegralSum.lean)

**At three distinct finite places the residue field must contain a primitive $p$th root of unity.**
Let $A^p+B^p+C^p=0$ in a totally real number field, with $ABC\ne0$
and $p\ge5$ prime. Suppose every ramification index above $p$ is
less than $p-1$, as holds in every quadratic field. By the preceding
result applied to $x=-A/C,y=-B/C$, there is a finite place $v$ with
$v(A+B)<v(C)$. Locally scale the triple to minimum valuation zero.
Then $v(C)=k>0$, and both $A,B$ are units by the Fermat equation.
Put $r=-A/B$. If its residue equals one and the residue characteristic
differs from $p$, the binomial expansion gives
$v(r^p-1)=v(r-1)$. In residue characteristic $p$, the same expansion
gives $v(r^p-1)=v(p)+v(r-1)$, since
$(p-1)v(r-1)>v(p)$. But $v(r^p-1)=pk$, so in either case
$v(r-1)\ge k$, contradicting $v(A+B)<k$.
Since $r^p$ reduces to one, the residue of $r$ has exact order $p$.
Apply this argument with each coordinate as denominator. Each chosen
place has just one coordinate of positive valuation, so the places are
distinct. In a real quadratic field their underlying rational primes
satisfy $q\equiv\pm1\pmod p$, with the minus sign possible only at
an inert prime. At least two underlying rational primes are needed.
In particular, in any affine normalization over a real quadratic field
there must be a denominator prime above some $q\ge2p-1$. Indeed the
place chosen for that normalization has this congruence, and $p-1,p+1$
are even and exceed two. If all affine denominators are supported on
rational primes at most $H$, then $p\le(H+1)/2$.

For a check, the three roots from the specialization $t=9/4$ of Kraus's conic family
$25T^3-25T^2-100T+101$ form a Fermat triple at exponent five.
The cubic splits modulo 101 with roots $0,29,73$. The negative ratio
$-29/73\equiv84\pmod{101}$ has order five. Permuting the three
roots gives the three choices of vanishing coordinate.
[Real-field construction](real-embeddings/fermat-real-degrees.pdf)

**In an imaginary quadratic field, integral affine coordinates force torsion or a cusp.**
Suppose $x,y\ne0$ are algebraic integers and $x^p+y^p=1$ for a prime
$p\ge5$. Write $u=|x|^2,v=|y|^2$. The reverse triangle inequality
gives $|u^{p/2}-v^{p/2}|\le1$. Since $(v+1)^{p/2}>v^{p/2}+1$ for
$v>0$, we get $|u-v|<1$. These norms are integers, so $u=v$.
The complex numbers $x^p,y^p$ have equal modulus and sum one, giving
$y^p=\bar x^p$. The integer $t=x+\bar x$ divides
$x^p+\bar x^p=1$ in the ring of integers, hence $t=\pm1$.
Reduction modulo $p$ gives $t^p\equiv1$, so $t=1$.
Expanding $(x+\bar x)^p-x^p-\bar x^p=0$ and dividing by
$p x\bar x$ gives $\bar x^{p-2}+xQ=0$ with $Q$ integral.
Modulo $(x)$, the first term is one because $\bar x=1-x$. Thus
$x$ is a unit. Equality of norms makes $y$ a unit as well, and
imaginary quadratic units are roots of unity.

Combined, the real and imaginary cases show that every non-torsion
quadratic Fermat point has **all six ordered ratios of its three
projective coordinates nonintegral**. Indeed, if one affine coordinate is
integral, the equation makes the other integral by transitivity of
integrality. Permuting the homogeneous coordinates treats every ratio.
These assertions concern the ratios, independently of projective scaling.

Over every CM field, a [global unit coordinate](real-embeddings/cm-unit-coordinates.md) forces both affine coordinates to be roots of unity at every integer exponent greater than two. The result applies without a bound on the field degree.

**The distinguished line has no non-torsion points over any CM field.**
For a prime $p\ge5$, let $x+y=x^p+y^p=1$, $xy\ne0$, and let $K$ be a CM field
containing $x,y$, with complex conjugation $c$.
Both coordinates are algebraic integers, since
$(T^p+(1-T)^p-1)/p$ is monic integral. Expanding
$(x+y)^p-x^p-y^p=0$ as above makes both units.
For every embedding of $K$, the real number $xc(x)-yc(y)$ has
absolute value less than one by the same norm inequality. It is an
algebraic integer, so vanishes. The unit $r=x/y$ now has absolute
value one at every embedding. Kronecker's theorem makes it a root of
unity, of order $m$, say. The equation gives $(1+r)^p=1+r^p$.
For $m\ge4$, choose an embedding taking $r$ to
$\exp(2\pi i/m)$. The left side then has modulus at least
$(\sqrt2)^p>2$, which contradicts the right side. Orders one and two
are impossible since $2^p\ne2$ and $x+y\ne0$. For $m=3$,
$y=1/(1+r)$ and $x=ry$ are both roots of unity.
In particular, the residue field of each non-torsion point supplied
by the distinguished line cannot embed into a CM field. The local
denominator argument and the imaginary quadratic and CM deductions
above are manuscript proofs.

## The minimum over CM fields

Let $D_{\rm CM}(p)$ be the least degree over $\mathbb Q$ of a CM field
containing a non-torsion torus point on $x^p+y^p=1$. A CM field is a
totally imaginary quadratic extension of a totally real number field.
For every odd prime $p$ there exist infinitely many linearly disjoint
CM fields of degree $p-1$ containing such a point. For sufficiently
large $p$, the [conditional low-degree classification](conic-exclusion/finite-threshold.md)
would therefore imply **$D_{\rm CM}(p)=p-1$**. The construction and
the exclusion on the distinguished line above are unconditional.

There is a sharp unconditional conclusion for every prime $p\ge7$.
The least degree occurring for **infinitely many distinct non-torsion
points whose residue fields are CM** is exactly $p-1$. The upper
bound follows from the construction below. The lower bound follows
from Debarre and Klassen's finiteness theorem for smooth plane curves.
It permits finitely many points of smaller degree at a fixed exponent.
[Debarre–Klassen](https://arxiv.org/abs/alg-geom/9210004)

Fix a rational prime $q\ne p$ and put
$$
G_{p,q}(T)=T^p+(q-T)^p+1.
$$
This is the rescaling $q^pK_{1/q,p}(T/q)$ of a polynomial studied
by Karapetyan and Hambardzumyan. Their Theorems 1.3(d) and 1.6 already
give its irreducibility and vertical root locus. The direct proofs
below record the ramification and CM consequences in this notation.
[Karapetyan–Hambardzumyan](https://arxiv.org/html/2510.00020v4)

Its degree is $p-1$ and its leading coefficient is $pq$. Its constant
term $q^p+1$ is a $q$-adic unit, and every nonconstant coefficient is
divisible by $q$. The reciprocal is Eisenstein at $q$, since $q^2$
does not divide $pq$. Hence every root $\alpha$ has degree $p-1$.
The place above $q$ is totally ramified. The coordinates $-\alpha$
and $\alpha-q$ satisfy the affine Fermat equation.

Every root of $G_{p,q}$ has real part $q/2$. To see this, write
$T(\theta)=q(1+i\tan\theta)/2$ and $g=(p-1)/2$. At
$\theta=k\pi/p$ for $-g\le k\le g$ the value of the polynomial is
$$
1+2(-1)^k\left(\frac{q}{2\cos\theta}\right)^p.
$$
It has sign $(-1)^k$, since $q\ge2$ and $\cos\theta>0$.
Along this entire vertical line $q-T=\bar T$, so the polynomial takes
real values. Consecutive sample angles give $p-1$ distinct roots.
None is real, because $G_{p,q}(q/2)>0$. Put $z=2\alpha-q$.
Every conjugate of $z^2$ is negative real, and $z$ is purely imaginary
and nonzero at every embedding. Thus $\mathbb Q(z^2)$ is totally real,
and $\mathbb Q(\alpha)=\mathbb Q(z)$ is its totally imaginary
quadratic extension. Finally $|\alpha|>q/2\ge1$, so the point is
non-torsion.

Choose each new $q$ unramified in the compositum of the previously
constructed fields. The reciprocal remains Eisenstein at a place over
$q$ in the compositum, so adjoining the new root again multiplies
the degree by $p-1$. This proves the linear disjointness assertion.

For the lower bound, a point over a CM field of degree at most $p-2$
itself has degree at most $p-2$. The conditional classification places
every such point on $x+y=1$ for all primes above its explicit cutoff.
The unconditional exclusion on that line then forces a cusp or a
torsion point. This last deduction requires the global manuscript
argument, which awaits independent review.

## A depth bound for lines carrying a quadratic point

Suppose the primitive rational line $aX+bY+cZ=0$ reduces to $X+Y=0$ modulo an odd prime $p\ge5$. Thus $p\nmid ab$, $a\equiv b\pmod p$. If $c\ne0$ and the line contains a Fermat point of degree $2\le d\le p-2$, then
$$
 v_p(c)\ \ge\ \left\lceil\frac{p-1}{d}\right\rceil-1,\qquad v_p(a-b)\ \ge\ \left\lceil\frac{p-1}{d}\right\rceil .
$$
We use $v_p(0)=+\infty$. In particular, a quadratic point on such a line requires both $p^{(p-3)/2}\mid c$ and $p^{(p-1)/2}\mid a-b$. This applies at each of the three cusp tangents by permutation. Every quadratic point spans a rational line with its conjugate, which makes this an unconditional restriction on one of the four possible reductions of that line, up to permutation. The fourth reduction is the distinguished line itself. [Four reduction classes](degree-reductions.pdf)

Put $s=v_p(c)$, $k=v_p(b^p-a^p)$, with $k=+\infty$ if $a=b$. In the chart $X=1$, with $T=Z/X$, the section polynomial is
$$
 F(T)=b^p(1+T^p)-(a+cT)^p.
$$
The leading coefficient is a unit, so the section has no point outside the chart. Every intermediate coefficient at index $i$ has valuation $1+is$. If $(p-1)k\le p(s+1)$, the Newton polygon consists of a single segment and every root has valuation $k/p$. Unless $p\mid k$, this requires ramification index divisible by $p$, impossible in degree $d<p$. If $p\mid k$, then $k\ge p$ and the assumed inequality gives $s+1\ge p-1$.

If $(p-1)k>p(s+1)$, the polygon has a segment of length $p-1$ from $(1,s+1)$ to $(p,0)$, and the one remaining root lies in $\mathbb Q_p$. When $k$ is infinite the remaining root is zero. Write $g=\gcd(s+1,p-1)$ and $n=(p-1)/g$. Each root $\alpha$ of the long segment has valuation $(s+1)/(p-1)$, so its ramification index is divisible by $n$. A rational irreducible factor of degree at least two must contain such a root, hence $d\ge n\ge(p-1)/(s+1)$. For $a\ne b$, the binomial expansion gives $v_p(a-b)=k-1$ because $a,b$ are congruent units and $p$ is odd. In the single-segment case $k-1\ge p-1$. In the two-segment case $k>s+1$ gives $k-1\ge s+1$. These give the second bound.

There is also a residue-degree condition. For a long-segment root the unit $u=\alpha^n/p^{(s+1)/g}$ satisfies
$$
 \bar u^g = D,\qquad D=\overline{c/(p^s b)}\in\mathbb F_p^\times .
$$
Indeed only the leading and linear terms have minimal valuation. Divide their equality modulo higher valuation by $p^{s+1}\alpha$ and use $a^{p-1}\equiv1\pmod p$. Frobenius sends $\bar u$ to $D^n\bar u$, and fixes $D^n$. Its order on this element divides the residue degree, so $\operatorname{ord}(D^n)$ divides that degree. Each long-segment factor over $\mathbb Q_p$ has degree divisible by $n\operatorname{ord}(D^n)$. Every rational factor therefore has degree congruent to zero or one modulo this integer.

For a quadratic point there is a sharper alternative. If $s<p-2$, the single-segment case is impossible. In the other case $n$ divides a local degree at most two and $s+1<p-1$ forces $n>1$. Thus $n=2$, $g=(p-1)/2$ and $s=(p-3)/2$. The local degree is exactly two, its ramification index is two, and its residue degree is one. It follows that $D^2=1$ in $\mathbb F_p$ and $p$ ramifies in the quadratic point field. In particular an unramified quadratic point would force $p^{p-2}\mid c$. The local depth bound is sharp at eleven. With $a=1+11^5$, $b=1$, $c=11^4$, the local factor degrees are $1,2,2,2,2,2$. These quadratic factors are local witnesses only.

For example, if $a\equiv b\pmod{p^2}$, $s=1$, and $c/(pb)$ is a nonsquare modulo $p$, then $k\ge3$ by the binomial expansion. Here $g=2$ and $D^n=-1$, giving local degrees exactly $1,p-1$. At each cusp tangent this eliminates another $(p-1)/2$ of the lifts modulo $p^2$, in addition to the $p(p-1)$ from the first-order test. For the quadratic bound the omitted case $c=0$ contributes no quadratic points. The equation then fixes a rational ratio and asks for a $p$th root of a rational number. A nonzero reducible prime-degree binomial would have a rational root, excluded here by Fermat's last theorem. A zero right-hand side gives only the cusp.

Lean checks the Frobenius multiplier lemma used in the residue-degree condition. The Newton polygon and its application are the written argument above. Direct local factorizations include both the case of degrees $1,p-1$ and a square residue with degrees $1,3,3$ at seven. Run `gp -fq check_cusp_residue.gp` in the line directory. [Lean lemma](line-irreducibility/CuspResidue.lean) · [PARI calculations](line-irreducibility/check_cusp_residue.gp)

### A simultaneous restriction at the other rational primes

Suppose $aX+bY+cZ=0$ is a primitive integral line with $abc\ne0$ and a Fermat point of degree $2\le d\le p-2$ for prime $p\ge5$. Put $L=\lceil(p-1)/d\rceil$ and let $M$ be the product of primes $q\ne p$ dividing both $c$ and $a^p-b^p$. Then
$$
 M^L\mid c,\qquad M^{L+1}\mid a^p-b^p .
$$
For $M_0$ the product of the same primes unramified in the point field, one has $M_0^{p-1}\mid c$ and $M_0^p\mid a^p-b^p$. These conditions apply to all three permutations of the coefficients. For example if exactly $c$ is even, a quadratic point forces $2^{(p-1)/2}\mid c$ and $2^{(p+1)/2}\mid a-b$.

Indeed fix such a $q$. Both $a,b$ are units at $q$ by primitivity. In the same section polynomial $F(T)$ the leading coefficient is a unit. Write $t=v_q(c)$ and $k=v_q(b^p-a^p)$, allowing infinite $k$. The linear coefficient has valuation exactly $t$ because $q\ne p$, and the intermediate coefficients at index $i$ have valuation at least $it$. If $(p-1)k\le pt$, the polygon is a single segment. A point of degree less than $p$ then forces $p\mid k$, so $k\ge p$ and $t\ge p-1$. In the other case the segment from $(1,t)$ to $(p,0)$ has length $p-1$, and at most one root lies outside it. An irreducible rational factor of degree at least two must contain a root on this segment. The ramification index of its local field is divisible by $(p-1)/\gcd(t,p-1)$, giving $t\ge L$ and $k\ge t+1$. If $q$ is unramified, $p-1\mid t$. These inequalities prove the simultaneous divisibilities. For the example at two, $v_2(a^p-b^p)=v_2(a-b)$ for odd units because $p$ is odd.

Here is an explicit family where a second prime settles the global factorization for every exponent. Write $g=(p-1)/2$ and take
$$
 b=1,\qquad a=1+2p^g,\qquad c=(p+1)p^{g-1}.
$$
At $p$ the local factor degrees are $1$ and $g$ copies of $2$. All quadratic factors split over the same field $\mathbb Q_p(\sqrt p)$. To see this write $\pi=\sqrt p$ and substitute $T=\pi U$. The polynomial $F(\pi U)/\pi^p$ is integral. Its reduction modulo $\pi$ is $U^p-U$. Indeed its constant term has $p$-valuation $g+1$ before scaling, its linear term has valuation $g$ and unit part $-1\bmod p$, and all the other intermediate terms vanish after scaling. Its $p$ distinct residue roots lift uniquely. The nonzero residues give roots of $F$ of valuation $1/2$, so their fields have degree exactly two; the remaining root is rational over $\mathbb Q_p$ by uniqueness and conjugation. At two the leading coefficient of $F$ is odd, every intermediate coefficient is even and $1-a^p\equiv2\pmod4$. Thus $F$ is Eisenstein over $\mathbb Q_2$ and is irreducible over $\mathbb Q$. In particular these lines attain the quadratic depth boundary at $p$ for every exponent while their global intersection is a single point of degree $p$. [Reproducible local factorizations](line-irreducibility/check_cusp_residue.gp)

## Congruence tests for Mirimanoff's conjecture

Debarre and Klassen asked which points of degree at most $p-2$ occur anywhere on the Fermat curve. In their construction the distinguished line supplies a residual polynomial of degree $p-5$ or $p-7$. Proving its irreducibility determines the smallest degree on that line. A whole-curve classification also requires excluding points away from the line. [Debarre and Klassen, §6](https://www.math.ens.psl.eu/~debarre/26.pdf)

Helou's invariant polynomial $T_p(J)$ has one sixth the degree of the residual line polynomial and the same number of rational irreducible factors. Finite certificates give irreducibility for $p=10009,10037,65537$, whose invariant degrees are 1667, 1672 and 10922. For each auxiliary prime, factor the monic invariant polynomial and compute the subset sums of the factor degrees, including multiplicities. A rational factor has the same degree after reduction at every prime. Intersecting the lists eliminates every degree between one and half the polynomial degree. The last surviving degree at $p=10009$ is eliminated modulo 29. At $p=65537$ the degree-10887 factor modulo 3 leaves any smaller rational factor of degree at most 35. Modulo 7 such a factor could only divide the squared linear factor. Modulo 5 there is just one linear factor and no quadratic irreducible factor, and modulo 11 there is no linear factor. Thus the residual line section is a single closed point of degree 65532. [Tzermias, Section 2](https://doi.org/10.4153/CMB-2007-030-7) · [Finite certificate](mirimanoff/check_factor_degrees.py)

For $p=65537$ the verifier multiplies the factors back, checks each one for irreducibility in a second FLINT polynomial representation, and compares all four degree lists with the Lean file. Lean proves the implication from those four modular factorizations to irreducibility over $\mathbb Q$, including the subset-sum calculation and the use of Gauss's lemma. Construction of the integer polynomial and calculation of the finite-field factors take place in Python. [Lean proof](mirimanoff/ModularDegrees.lean)

The coefficient computation follows from the three roots of $z^3-Az-B$. Their power sums $s_n$ satisfy $\sum_{n\ge1}s_n t^n/n=-\log(1-At^2-Bt^3)$. The coefficient of $A^a B^b$ in $s_p/p$ is $\binom{a+b}{a}/(a+b)$ for $2a+3b=p$. Ordering terms by increasing $a$ and removing a common monomial gives $T_p$ in $J=A^3/B^2$. Indeed the triple $(x,1,-1-x)$ gives $A=x^2+x+1$ and $B=-x(x+1)$, the invariant in Tzermias's formula. Run `python check_factor_degrees.py` in `mirimanoff/` with the python-flint dependency used for exponent nineteen.

**Fixed moduli leave a provable obstruction.** Fix $m\ge2$ and any monic $G\in\mathbb Z[J]$ of positive degree. There are arbitrarily large primes $p\equiv1\pmod6$, coprime to $m$, for which $G$ divides $T_p$ modulo $m$. In particular one can prescribe any fixed positive factor degree and any finite collection of auxiliary prime powers simultaneously.

To see this, work in the finite ring $A=(\mathbb Z/m)[J]/(G)$ and let $j$ be the class of $J$. Write $R_n=R_n(j,1)$ for Tzermias's unnormalized polynomial, so that $R_p=pT_p(j)$. Lemma 2.1 advances a triple $(u,v,w)=(R_n,R_{n+6},R_{n+12})$ to
$$
(v,w,u+(6j-j^2-3)v+(2j+3)w).
$$
This map has an inverse over every ring. Start it at $(0,7,13(j+2))$, indexed by $n=1$. Direct calculation gives $R_{19}=19(j^2+7j+3)$ and $R_{25}=25j^3+375j^2+630j+100$, agreeing with Tzermias's initial polynomials; the published recurrence applies from $n=13$ onward on this progression. Let $h$ be the order of the permutation of $A^3$. At every prime $p\equiv1\pmod{6h}$ the first component returns to zero. Such primes are arbitrarily large. Taking $p>m$ makes $p$ a unit in $A$, proving the divisibility. Lean checks the two initial transitions and the existence of arbitrarily large prime returns in every finite commutative ring. The identification with $R_n$ uses the published recurrence. [Lean proof](mirimanoff/ModularRecurrence.lean) · [Published recurrence and initial polynomials](https://doi.org/10.4153/CMB-2007-030-7)
