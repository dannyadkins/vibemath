# Three logarithm coordinates at the exponent prime

**[Minimum degree through 10,000](ten-thousand.md).** The computer-assisted proof drafts now cover all 1,225 prime exponents $11\le p<10000$. The predicted minimum is $p-5$ for $p\equiv5\bmod6$ and $p-7$ for $p\equiv1\bmod6$. They also classify all points through degree $p-1$. The proof needs independent review and the result for arbitrary primes remains open.

**[Permutation symmetry at bounded irregularity](fixed-irregularity.md).** For any fixed $r$, the proof draft gives full permutation symmetry of noncuspidal reductions through degree $p-1$ at all sufficiently large primes having at most $r$ irregular pairs. The threshold is computable in principle. The argument uses a [classification of sequences fixed by binomial inversion](binomial-rank.md) with finite-dimensional span under multiplicative translations. Controlling the multiplicities between different orbits and lifting to characteristic zero remain separate steps.

**[A lower bound for the number of cyclotomic terms](sparse-units.md).** For a permutation-invariant measure satisfying the unit equations, any solution beyond the line and sixth-root controls needs at least $c\sqrt{\log p/\log\log p}$ terms of the form $c_i a_i^s$ in its unit coordinates. This applies to arbitrary indices and includes irregular primes. A direct test through 10,000 also excludes any solution supported on the four control indices and two additional indices. The case of many terms remains open.

The [simultaneous dilation test](unit-dilation.md) handles growing sets of unit indices. In particular it proves the same two-control conclusion for all indices up to $\lfloor\sqrt{p/2}\rfloor$ used together, and for certain sets of large indices with small multiples modulo $p$.

**[Symmetry and uniqueness past halfway](saddle-reflection.md).** For each fixed $C$, at all sufficiently large regular primes the proof draft gives uniqueness of rational effective divisors with given reduction and permutation symmetry of closed points through degree $(p-1)/2+C$. There is no bound on cluster sizes. The proof uses a reflection identity, continuation along $2$-adic discs, and Baker–Brumer. It leaves the existence of lifts of symmetric nonstandard reductions open.

**[A growing interval past halfway](quarter-det.md).** At large regular primes the comparison with standard centers now reaches degree $(p-1)/2+C$ with $C$ growing on the order of $\sqrt{\log p/\log\log p}$. For any fixed $0<\alpha<1/3$ one can use $C=\lfloor p^\alpha\rfloor$ outside a set of density zero among all primes. This applies when every reduction is a cusp or a sixth root. A more general test allows other nodes with bounds on their multiplicities. The proof uses an exact determinant valuation and a [Lean proof of the perturbed Vandermonde factorization](QuarterDet.lean). The general minimum remains open.

The [parity and irrationality argument](parity-kernel.md) allows **any fixed bound** on multiplicities at nonstandard nodes outside the prime field, with no restriction at the sixth roots, cusps or prime-field nodes. For every fixed $C$ this gives uniqueness for the prescribed reduction and permutation symmetry of closed points through degree $(p-1)/2+C$ at all sufficiently large regular primes. The threshold is computable in principle.

**Uniform result at regular primes.** Write $g=(p-1)/2$. The [higher moment and reflection argument](half-window.md) extends the [permutation comparison](fourth-lift.md) to degree $\min(g+28,p-6)$ at regular primes $p\ge11$. In this range the Galois orbit contains every coordinate permutation. Any non-torsion point has degree divisible by six and an $S_3$ subgroup in its field automorphism group. The comparison with standard centers extends through $\min(g+80,p-6)$ for divisors with only standard reductions. For every rational line except $X+Y+Z=0$, the [section remaining after removing rational cusps](orbit-lift.md#every-rational-line-other-than-the-distinguished-one) is empty or irreducible. The shorter proof of the first three equations uses [first descent](first-descent.md). These arguments require independent review.

The [local degree test](local-degrees.md) applies through degree $p-2$ for regular $p\equiv1\bmod6$. For example if there are at most two places above $p$, a point outside the standard list requires exactly two places with equal local degrees and both residue degrees divisible by three. The same test works for $p\equiv5\bmod6$ under the stated bound on the contribution of places with even residue degree.

The [sixth-root test](edge-gcd.md) and [odd derivative argument](cusp-parity.md) exclude nonstandard points over fields of degree $d\le p-2$ with one place above a regular $p$ if $p\le48016$ or $d\le32009$. The [rotated pole argument](rotated-poles.md) shows that for $p\le64058$ or $d\le48055$, a nonstandard point requires ramification divisible by three and even residue degree. For $p-16003<d\le p-2$, a nonstandard point generating a one-place field would have even degree and local coordinate order of index divisible by $p^{d/2-1}$.

The [comparison of rational lifts](first-cut.md) gives uniqueness for a prescribed reduction through degree $9p/10$ at regular primes if no node outside the prime field occurs more than $\sqrt p/100$ times. If $K$ conjugates reduce to cusps, the same multiplicity bound forces permutation symmetry for $d+K/2\le9p/10$. For every fixed $\delta>0$ the proportion $9/10$ can be replaced by $1-\delta$ for sufficiently large $p$, with the multiplicity constant depending on $\delta$. A separate cubic inequality treats small multiplicities, with uniqueness through degree $p-6$ when all these multiplicities are at most seven.

The [concentration argument](concentration.md) gives a test through degree $13p/20$ at regular primes. If the Galois orbit misses a coordinate permutation then more than $3p/100$ conjugates reduce to a set of at most $7\sqrt p/12$ nodes outside the prime field. The maximum multiplicity outside the prime field must exceed $\sqrt p/7$, or $\sqrt p/4$ through degree $5p/8$.

The [line calculation](line-jets.md) excludes logarithm digits given by arbitrary jets through order four along the entire reduction line at regular primes from 17. This excludes a space of dimension $5p-20$ except for zero. Through order three the first four zero moments suffice. The [higher equations](jet-minors.md) extend this to order seven for all 721 regular primes from 41 through 9973, using a determinant of size three.

The [one-cusp calculation](cusp-jets.md) gives logarithm constraints through odd index $p-5-O(p^{2/3})$ at regular primes. It excludes a triangular space of logarithm digits of dimension $d(d+1)/2$ for $3d\le p+4$ at regular primes from 17. This supplies part of the totally ramified argument without testing slopes.

The [Hecke calculation](hecke.md) gives a uniform rank criterion for the enlarged auxiliary exterior system at every prime $p\ge11$. It has full column rank at even $8\le n\le p-3$ exactly when $p\nmid B_n$. The [divided polynomial](period-regulator.md) computes the corresponding arithmetic rows modulo $p$ and eliminates the explicit Bernoulli products in the long pairs. The [irregular cup-product test](cup.md) detects nonzero symbols at all 631 irregular pairs below 10000, subject to review of the comparison and calculations. A [two-operator calculation](two-operators.md) recovers all 6,448 arithmetic rows and 631 depth values used below. The rank of the arithmetic system on arbitrary orbits remains open.

**Degree $p-1$.** A [pencil argument](pencil.md) gives a proof draft at all 1,225 prime exponents from 11 through 9973. Every closed point of degree exactly $p-1$ is the intersection with a rational line through a rational cusp after removing the cusp. This includes a separate test at total ramification. The arithmetic and analytic steps require independent review.

The [ramified slope argument](slope-moments.md) strengthens the triple-root test in the single-cusp case. At regular primes, outside [at most 91 offsets](slope-count.md), a surviving unit slope would force a root of multiplicity at least eleven in a related polynomial. The unbounded case remains open.

**Classification through degree $p-2$.** The [lifting argument](rigidity.md) and [enlarged matrix tests](rigidity.md#using-the-degree-p--1-tests) give a proof draft for all 1,225 primes from 11 through 9973. The only closed points in this range are the three rational cusps, the pair of sixth roots and one further closed point on $X+Y+Z=0$, of degree $p-5$ or $p-7$ according as $p$ is five or one modulo six. The [arithmetic tests](arithmetic.md) alone give irreducibility of that residual intersection at all 1,225 primes from 11 through 9973. The geometric and arithmetic arguments and the computations need independent review. The general case remains open.

The [finite logarithm estimate](sparse-logs.md) proves that a nonzero permutation-invariant difference of reductions of mass zero must have at least $c\log\log p$ nonzero moments for sufficiently large $p$. It also eliminates the alternating part of the reduction through degree $p-1$ if the irregularity is at most $c'\log\log p$, for positive absolute constants. The standard representation remains a separate obstruction.

The [dilation and multiplicativity argument](two-dilations.md), together with the [short-index recurrence](two-indices.md), gives a proof draft of permutation symmetry of the noncuspidal reductions through degree $p-1$ for **every prime of irregularity two**. This removes the restriction on the smaller index. A separate bound in the same argument limits the number of cusp reductions in a potential failure of symmetry for any number of irregular indices.

The [interval of roots argument](sparse-interval.md) gives permutation symmetry when all missing indices lie far enough above the midpoint. With two missing indices a gap greater than $\sqrt p$ suffices. For any fixed number of indices the required gap is sublinear in $p$.

The [harmonic sum argument](period-shift.md) gives permutation symmetry through degree $p-1$ when every missing odd character index $a$ satisfies $a\le J$ or $p-1-a\le B$ with $2B+3J(J+1)\le(p-1)/2$. This permits a growing number of missing indices.

The [integer matrices from residues](residual.md) exclude standard-disk configurations at every regular nonsplit prime when the second largest cusp count is at most 170 and the count at each sixth root is at most 85. Each size uses a matrix independent of the prime.

A [direct binomial calculation](direct.md) independently checks the standard-disk ranks at all 333 nonsplit primes from 29 through 4973 by reducing to three permutation tests and two parity tests.

The [finite difference calculation](nested.md) removes a large cusp with all its corrections. It completes the proof drafts at **all 665 primes from 11 through 4999**. The [recorded ranks](nested.txt) cover 333 primes congruent to five modulo six from 29 through 4973.

The [arithmetic orbit calculation](arithmetic.md) gives the exact minimum in the proof drafts at all **531 primes congruent to one modulo six between 1000 and 10000**. All 1,061 primes in this interval pass the nonstandard orbit and depth tests. The [weighted regulator equations](weighted.md) reduce the size of the exterior calculation to at most $\lfloor(n-4)/4\rfloor$ columns for a row of index $n$.

The [rational boundary calculation](auxiliary.md) gives rank $(p-1)/2-3$ on the global unit coordinates for **every prime from 11 through 997**. All 37,481 rows were computed. Through degree $p-2$ the resulting proof draft allows either no nonstandard reductions or the entire residual line with its exact multiplicities.

The [quadratic character correction](quadratic.md) supplies the omitted matrix rows at 139, 211 and 283. The full matrix has rank $(p-1)/2-3$ at every prime from 11 through 293, before imposing permutation symmetry. The general rank question remains open.

The [global unit matrix](lifted.md) extends the coordinate calculation to irregular primes under explicit hypotheses, using a cup product at each missing index. It leaves precisely the line on the nonstandard orbits at all 14 irregular primes through 293. The [simple-root argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree) removes a separate hypothesis on lifting the line of multiplicities to integers at all primes.

The [two calibrated equations](cauchy.md) give computer-assisted proof drafts for 70 more primes between 1000 and 5000, all congruent to one modulo six. At 14 of them the first equation suffices. Two calculations reproduce the inputs to the [Lean bounds](NinthCertificates.lean).

The [49 cases above 601 through 997](thousand.md) give computer-assisted proof drafts covering **all 164 primes from 11 through 997**. The [coverage audit](thousand.py) checks the tables against the prime list. The geometric and arithmetic arguments require independent review.

The [rank test for several missing characters](irregular-table.md) gives permutation symmetry of the noncuspidal reductions through degree $p-1$ at every prime $11\le p<2^{31}$. It uses the published irregular indices and at most nine matrix rows per prime. This addresses the symmetry step alone.

The [single irregular index argument](irregular-index.md) recovers permutation symmetry of all noncuspidal reductions through degree $p-1$ at every prime of irregularity one. This is a uniform restriction on the specialization, with the logarithm and multiplicity problems still separate.

The [shifted regulator test](shifted.md) gives a second necessary condition on a first surviving sixth-root index in the absence of cusp terms. It rules out 951 of 952 tested indices on its own. The series test rules out the remaining one.

The [homogeneous equations](homogeneous.md) remove the additive term of the higher plane relations by one more division. In the absence of cusp terms, the first surviving sixth-root index in each residue class modulo three must be even. The least index also forces the coefficient in (82).

The [two-end calculation](edges.md) covers standard reductions at every regular prime congruent to 5 modulo 6 when each sixth-root cluster has size at most **18**, with arbitrary allowed cusp counts. It also gives a second degree inequality allowing unbounded cluster size.

The [mixed cusp calculation](mixed.md) adds distributions where the two largest cusp counts sum to at most 46 to the following sixth-root test. It uses integer matrices to eliminate the cusp terms first.

The [extreme-coefficient test](obstruction.md) excludes specialization entirely to the sixth-root pair at all regular primes congruent to 5 modulo 6 from 11 through 15,000. It allows the full cluster size under the degree bound in that case. Cusp columns require a separate argument.

The [full-Jacobian division argument](plane.md) gives another proof draft for the first three equations at regular primes. It derives further relations for odd moments from [polynomial interpolation on the reduction line](plane.md#the-interpolation-space).

The [coordinate-symbol argument](full.md) gives a proposed extension of the derivative equations to **all even indices through $p-3$** at regular primes. The [comparison with the moment formula](full.py) checks 2,013 rows through 229, with two omitted rows. This approach uses [pairs of symbols and exterior products](pairs.md) to account for ramified points. The arguments require independent review.

The [moment transform](moments.md) expresses all the derivative equations using one polynomial in the permutation invariant. It gives a reconstruction theorem for the multiplicities from centered moments. [Lean checks the reconstruction](Moments.lean) given the degree and leading coefficient calculation. The general rank question remains open.

The [derivative in the quotient parameter](derivative.md) proposes a sequence of equations through index $(p-1)/2-3$ at regular primes under explicit hypotheses. [Geometric orbit tests](geometric.py) leave precisely the line of known multiplicities for every regular prime from 47 to 229. The proof and the extension of the rank result beyond the examples need further work.

The [polynomial formula for specialization weights](primitive.md) removes the apparent poles, gives a closed expression for the standard pair, and explains why the first three tests in the higher descent can repeat across quotient choices. At 311, 331, 641 and 997 the fourth test gains rank when a second quotient is included.

The [rational function argument](poles.md) gives a uniform proof draft for the five standard disks at every regular $p\equiv1\bmod6$. At regular $p\equiv5\bmod6$ it applies when each sixth-root cluster has at most four points. [Two more equations in binomial coordinates](bernoulli.md) extend the bound to nine, using the local direction in place of a global reference point. The [additional quotient parameters](poles.md#all-quotient-parameters-at-regular-primes) are also available in finite rank computations via `fast_rank.cpp` with `--all`.

The [sixth and eighth descent](higher.md) gives [26 more proof drafts](higher.md#finite-results), covering the last gaps through 601. [Lean checks](HigherCertificates.lean) the resulting degree bounds given the reduced weight matrices. The descent and the matrix calculations require independent review.

The [irregular extension](irregular-four.md) uses a second family of cyclotomic units to control localization and gives 17 more minimum-degree drafts.

A [fourth descent](ninth.md) proposes a seventh equation, comparing a cyclic dilogarithm with the Coleman dilogarithm. Together with the sixth equation it gives [26 numerical certificates](NinthCertificates.lean), including 25 additional minima in the proof drafts.

The [weighted congruence](residue-test.md) combines the six logarithm equations below and in the subsequent notes. It gives a direct test for the proposed minimum at 38 primes through 991, including 83 and 337 where the residual polynomial has repeated roots modulo the exponent. [Lean certificates](OrbitCertificates.lean) verify the resulting bounds given the block sizes and weights.

At 61 the [search over the field of thirteen elements](sixty-one.md) rules out the six remaining multiplicity patterns and gives a proof draft of **$D(61)=54$**.

The [second-prime argument](permutation-descent.md) uses the same logarithm constraints on differences of divisors. It treats six further exponents where there are several nonstandard residue orbits. The [powered ratio calculation](forty-seven.md) also treats 47. The [fourth logarithm constraint](fourth.md) and [degree-ten search](seventy-one.md) treat 71. A [two-step descent](six.md) gives two more equations and a draft of the minimum at 127. A [depth bound at 37](thirty-seven.md) handles the first irregular exponent separately.

**Computer-assisted proof draft.** For the least field degree of a non-torsion point on $F_p:X^p+Y^p+Z^p=0$ this argument gives
$$
 D(29)=24,\qquad D(139)=132,\qquad D(181)=174.
$$
The proof uses regularity of these primes. It needs no assumption on the ranks of cyclic factors, the class group of a pure field, or an effective height inequality. The main step is to calculate three linear constraints on leading logarithms of rational classes at $p$. Every cyclic quotient used in the argument must pass its test on the **same divisor**. The proofs below have not been independently reviewed or fully formalized.

More generally let $d=p-6$ for $p\equiv5\bmod6$ and $d=p-8$ for $p\equiv1\bmod6$. Call the three rational cusps and the two points $(w,1-w,-1)$ with $w^2-w+1=0$ the standard points. At all primes in the table below, every rational effective divisor of degree at most $d$ specializing entirely to the five standard points at $p$ is supported on those very points in characteristic zero. For the seven rows with a single nonstandard orbit this proves the minimum is $d+1$.

## The depth obstruction

Let $p\ge11$ be regular, $P=p-1$, $g=P/2$, $K=\mathbb Q(\zeta_p)$, $F=\mathbb Q_p(\zeta_p)$, and $\chi$ the Teichmüller character of $\Delta=\operatorname{Gal}(F/\mathbb Q_p)$. Choose $\pi$ with $\pi^P=-p$ and $\sigma_a\pi=\chi(a)\pi$ for $\sigma_a\zeta_p=\zeta_p^a$. Indeed $(\zeta_p-1)^P/(-p)\equiv1$ modulo the maximal ideal by the cyclotomic polynomial. Correct by a principal unit, then reduce the Galois ratios to identify them.

For $1\le r\le p-2$ let $A_r$ be the Jacobian of the smooth completion of
$$
 H_r:\quad v^p=f(t)=t(1-t)^r.
$$
Use the action on divisor classes induced by $v\mapsto\zeta_p v$. The sum of the $p$ automorphisms acts by zero by descent to the $t$-line. Thus $\mathcal O_F=\mathbb Z_p[\zeta_p]$ acts on the pro-$p$ completion $M$ of $A_r(F)$. Write $\overline M=M/T$ for its quotient by torsion. This is a finite free $\mathcal O_F$-module since the compact local group has an open subgroup isomorphic to a lattice by the logarithm. The logarithm embeds $\overline M$ into $\operatorname{Lie}(A_r)(F)$. Depth means the largest $j$ such that a nonzero class belongs to $\pi^j\overline M$. Multiplication by $p$ increases depth by $P$. The endomorphism $\pi$ and the scalar $\pi$ on the Lie algebra play different roles.

We use two descent facts.

1. $T=A_r[(1-\zeta_p)^3]$ and $T/\pi T$ has character $\chi^{-2}$. The third kernel is defined over $K$. The fourth kernel generates a degree-$p$ extension totally ramified at $p$ for regular $p$. The Tate module is free of rank one over $\mathcal O_F$ by dimension and the cyclotomic action. Thus the kernels are cyclic over this ring, and even a single element of exact fourth order in this filtration would generate the fourth kernel. See [McCallum–Tzermias, §2, (2.2) and the characters of the generators](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf).
2. Any rational class with nonzero logarithm has depth **different from $-1,0,1$ modulo $P$**. For the untwisted quotient the first descent over $K$ injects into the local descent at $p$. Its Selmer generators are nonzero locally in distinct even characters between $g$ and $p-3$. This is [Shu, Lemma 4.10 and Theorem 4.16](https://arxiv.org/pdf/1809.09285#page=34), with twist one and $x=1-t$. The descent map is evaluation of a rational function, so it carries the ordinary character action. Local division of a global point by $1-\zeta_p$ gives a global point by injectivity and rationality of the kernel over $K$. This iterates and also works modulo $T$, which is global. Passage to pro-$p$ completions preserves the finite divisibility tests. If $E=\pi^j y$ modulo torsion with $E$ rational and $y$ primitive, then $y\bmod\pi$ has character $\chi^{-j}$ by injectivity of multiplication by $\pi$ on the free quotient. The character must occur in the global first quotient, giving the exclusion. See the [division argument](../twentynine/cyclotomic-depth.md).

## Local classes with prescribed leading logarithms

Write $t_*=1/(1+r)$, $u=f(t_*)$ and assume **$u^p-u\not\equiv0\bmod p^2$**. Retain only those $r$ satisfying this test. Put
$$
 b_i=ri\bmod p\in[1,p-1],\quad I_r=\{1\le i<p:\ i+b_i<p\},
 \quad h_i=\lfloor ri/p\rfloor,\quad C_i=\bar t_*^i(1-\bar t_*)^{b_i}.
$$
Use the $g$ differential coordinates
$$
 \eta_i=\frac{v^i(1-t)^{-h_i}}{p\,t(1-t)}\,dt
       =\frac{v^{i-1}(1-t)^{-h_i}}{1-(1+r)t}\,dv,\qquad i\in I_r .
$$
Their orders at the places over $0,1,\infty$ are $i-1,b_i-1,p-i-b_i-1$. They are a basis by distinct characters and Riemann–Hurwitz. In these coordinates the endomorphism $\pi$ acts on logarithms by the scalar $\chi(i)\pi$ in component $i$, first by pullback for polynomials in $\zeta_p$ and then by continuity.

**Local construction.** For $k=0,\ldots,g-2$ there is an invariant class $B_k$ in $\overline M$ of depth at least $k$, whose logarithm is integral and reduces to a nonzero multiple of $(C_i i^k)_i$. Depth is exactly $k$ for $k=0,1$. There is also an invariant $B_{-1}$ of exact depth $P-1$ whose logarithm **divided by $p$** is integral and reduces to a nonzero multiple of $(C_i/i)_i$.

Here and in the divisor test we integrate power series on analytic open disks. These give the abelian logarithm differences. Indeed Berkovich–Coleman integration on a disk integrates exact forms, and the tropical correction to the abelian integral is constant on a disk by [Katz–Rabinoff–Zureick-Brown, Propositions 3.16 and 3.21](https://arxiv.org/pdf/1504.00694#page=22). One can base change to the completed algebraic closure.

Take $v_0=u$ and work over an unramified extension $F'/F$ of degree at most two. In
$$
 v=v_0+\pi Y,\qquad t=t_*+\pi^g U
$$
divide $f(t)-v^p$ by $\pi^{2g}$. Since $f'(t_*)=0$ and $f''(t_*)/2$ is a unit, its reduction is a nondegenerate quadratic in $U$ with nonzero constant, independent of $Y$. All nonconstant coefficients of $(v^p-v_0^p)/\pi^{2g}$ are divisible by $\pi$. Choose a simple root $\bar s$ of the quadratic and lift it to a unit $s$ of $F'$. Hensel lifting gives $U(Y)\equiv s\bmod\pi$ in the integral restricted series ring, by Newton iteration from $s$ with a unit derivative. This gives an analytic graph over $Y$.

For $k=-1,0,\ldots,g-2$ set $l=g-k\ge2$, and move from $Y=0$ to $Y=\pi^{l-1}s$. Trace the resulting difference of points to $F$, calling the class $D_k$. Before tracing,
$$
 \eta_i=\pi^{1-g}(a_i+\pi R_i(Y))\,dY,\qquad
 \bar a_i=\frac{\bar v_0^{i-1}(1-\bar t_*)^{-h_i}}{-(1+r)\bar s},
$$
where $R_i$ is integral. The leading integral has valuation $l-g=-k$ in $\pi$-units. For an integrated term of index $n\ge1$ from the error series its excess valuation is at least
$$
 1+(n-1)(l-1)-P v_p(n)\ge1
$$
since $P v_p(n)\le n-1$. After multiplying the logarithm by the scalar $\pi^k$, the leading coefficient is $\bar s\bar a_i$, a common nonzero multiple of $C_i$. Indeed $\bar v_0=\bar t_*(1-\bar t_*)^r$. The leading coefficient is in the prime field, so trace multiplies it by $[F':F]$.

Project $D_k$ by the Galois idempotent of character $\chi^{-k}$, calling the result $Y_k$. The leading term survives because $\pi^{-k}$ has this character. For $k\ge0$ put $B_k=\pi^k Y_k$, now using the endomorphism. Put $B_{-1}=\pi^{P-1}Y_{-1}$. This proves the claimed leading logarithms and lower bounds on depths. The extra power of $p$ in the last case comes from the scalar $\pi^P=-p$.

To prove exact depth for $k=-1,0,1$, evaluate the descent function $1-t$. By the differential identity
$$
 dt=\frac{p\,t(1-t)}{v(1-(1+r)t)}\,dv
$$
the change in $t$ has valuation $P-k$, with leading coefficient in $\mathbb F_p^\times$ after division by $\pi^{P-k}$. In fact the same integration estimate applies after taking out $p\pi^{1-g}$, and the factor $s$ cancels as before. Hence the quotient of the two values of $1-t$, normed to $F$, belongs to $1+\pi^{P-k}\mathcal O_F$ with a nonzero first digit there. This digit survives the idempotent, since $P-k\equiv-k\bmod P$. Here one can use integer representatives for the idempotent coefficients modulo $p$ and multiply the conjugate units raised to these powers. None of these three units is a $p$th power. A $p$th root would reduce to one, and for $a\in\mathcal O_F$ the linear and final terms in $(1+\pi a)^p-1$ cancel modulo $\pi^{p+1}$ because $\bar a^p=\bar a$ and $\pi^P=-p$. All the middle terms vanish to that precision.

Evaluation modulo $p$th powers kills $\pi M$, equivalently $(1-\zeta_p)M$, by invariance of $t$ under the deck transformation. It is well defined on divisor classes since the divisor of $1-t$ is $p$ times a divisor, by Weil reciprocity. The three characters used here are distinct from $\chi^{-2}$. Thus their nonzero classes modulo $\pi$ persist on removing torsion. This proves the local construction.

## The three linear constraints

Let $E\in A_r(\mathbb Q)$, and suppose $\log E\in p^n\mathbb Z_p^g$ for some $n\ge1$ in the coordinates $\eta_i$. Then
$$
 p^{-n}\log E\bmod p\quad\in\quad
 \operatorname{span}_{\mathbb F_p}\{(C_i i^k)_{i\in I_r}: 2\le k\le g-2\}. \tag{1}
$$
Indeed the vectors $p^{-1}\log B_{-1},\log B_0,\ldots,\log B_{g-2}$ are an integral basis of the coordinate lattice. Their reductions give a Vandermonde matrix after multiplying each row by $i/C_i$ and rescaling columns. Thus in the free quotient
$$
 E=p^{n-1}a_{-1}B_{-1}+p^n\sum_{k=0}^{g-2}a_k B_k,\qquad a_k\in\mathbb Z_p.
$$
The equality follows by injectivity of the logarithm. No assertion that the entire coordinate lattice is a logarithm lattice is needed. If the first unit among $a_{-1},a_0,a_1$ occurs at index $k$, its term has depth exactly $nP+k$. Every other term has strictly greater depth, including any earlier term since its coefficient is divisible by $p$. This contradicts the depth obstruction. This proves (1), including the zero-log case. [Lean checks the filtered-group implication](FirstDigit.lean).

## A single system for all conjugates

Let $D$ be a rational effective divisor of degree at most $d$ specializing entirely to standard points, with multiplicities $s_X\ge s_Y\ge s_Z$ at the cusps after permuting coordinates. The two multiplicities at the sixth-root points agree by [regular-prime permutation symmetry](../cyclotomic-reduction/exponent-orbits.md), even when $w$ is in $\mathbb F_p$. Call their common value $h$. Thus the divisor $D_0$ of the corresponding characteristic-zero centers with these multiplicities is rational. For every retained $r$ apply (1) to the pushforward of $D-D_0$ along
$$
 x=-X/Z,\quad y=-Y/Z,\qquad t=x^p,\quad v=xy^r.
$$
In the chart $(x,y,-1)$ the pullback of $\eta_i$ is $x^{i-1}y^{b-p}\,dx$ with $b=b_i$. Write $c=p-i-b$. The same expression in the two cyclically permuted charts uses $(b,c,i)$ and $(c,i,b)$ respectively with factors $(-1)^{c+i}$ and $(-1)^{c+b}$. This follows by differentiating $(-y/x,1/x)$ and using $x^p+y^p=1$.

At a cusp take the vanishing affine coordinate as parameter $z$, using cyclic permutation. At $(w,1-w,-1)$ use $z=x/w-1$ with the actual sixth root $w$. All parameter values have valuation greater than $1/P$ with $v_p(p)=1$, because a local ramification index is at most $\deg D$. The indicated branch of the Fermat curve is a graph there. Indeed for the sixth-root chart put $y=(1-w)(1+u)$, so
$$
 (1+u)^p-1=\alpha((1+z)^p-1),\qquad
 \alpha=-w^p/(1-w)^p.
$$
At a cusp put $y=1+u$, replacing the right side by $-z^p$. After $z=\pi Z$, $u=\pi U$ and division by $p\pi$, the left side has integral coefficients and linear term $U$. Its compositional inverse is integral and converges for positive valuation. This gives the graph containing all the specified points and shows the parameters distinguish them.

For a geometric disk containing $s>0$ parameters $z_j$, form $Q(T)=\prod_j(1-z_jT)$. Its coefficients are integral in the unramified center field by local Galois invariance, and positive-degree coefficients are divisible by $p$. Suppose $D\ne D_0$. Let $n\ge1$ be the least valuation among all nonconstant coefficients in all these polynomials. The power sums $S_m=\sum_j z_j^m$ satisfy
$$
 v_p(S_m)\ge n\lceil m/s\rceil,\qquad
 S_m\equiv-m[T^m]Q(T)\pmod {p^{n+1}}\quad(1\le m\le s).
$$
Indeed $\sum S_m T^m=-TQ'/Q$. Each monomial contributing at index $m$ is a product of coefficients with indices summing to $m$, each index between $1$ and $s$. We now determine the digit of the integrated forms after summing over the disk and dividing by $p^n$.

### At a cusp

With the appropriate cyclic ordering $(a,b',c')$ and the indicated sign removed, the sum is
$$
 \sum_{j\ge0}(-1)^j\binom{b'/p-1}{j}
                     \frac{S_{a+pj}}{a+pj}.                    \tag{2}
$$
This is integration of $z^{a-1}(1-z^p)^{b'/p-1}dz$.

The loss from the scalar multiplying $S_{a+pj}$ is $j+v_p(j!)$ since $a+pj$ is a unit. For $j\ge p-1$, put $B=v_p(j!)\le j/(p-1)$. Then
$$
 s(j+B+1)\le sj+j+s\le sj+2j<pj .
$$
All such terms vanish after division by $p^n$ and reduction. The same estimates show convergence. For $0\le j<p-1$, one has $\lceil(a+pj)/s\rceil\ge j+1$. Thus all terms in (2) have valuation at least $n$. When $n>1$ only $j=0$ can contribute. Its digit at $a$ is $S_a/(ap^n)$ modulo $p$, zero for $a>s$.

For $n=1$, define $m$ to be the largest index of a coefficient of $Q$ of valuation one in this disk, or zero if there is none. For $1\le j<p-1$, any surviving monomial from the power sum must contain exactly $j+1$ factors, all of valuation one. Consequently
$$
 a+pj\le(j+1)m,\qquad 1\le a\le m-j(p-m).                        \tag{3}
$$
This is possible only for $m>g$, hence in at most one disk, which must be the first cusp by the ordering. For each $(a,j)$ in (3) the correction in (2) after division by $p$ and reduction is
$$
 (b')^j\cdot \frac{(-1)^j}{j!\,a}\cdot
          \frac{S_{a+pj}}{p^{j+1}}\pmod p.
$$
Only the first factor depends on the cyclic quotient when the index $a$ is fixed. We allow each remaining scalar to be an independent unknown. In particular, the leading $j=0$ digit at $a=m$ is nonzero if $m>0$. The estimate uses the largest index reaching the first digit, which can be smaller than the number of parameters in the disk.

### At a sixth-root point

Write the pullback as $\sum_{l\ge1} d_{l-1}z^{l-1}dz$. The coefficients are in the unramified field by formal inversion in characteristic zero. After $z=\pi Z$ all nonconstant coefficients of the integrand before $dz$ are in $\pi\mathcal O$ by the graph construction. Hence
$$
 v_p(d_{l-1})\ge-\lfloor(l-2)/P\rfloor\quad(l\ge2)
$$
and the constant is integral. For $l\le p$, the term $d_{l-1}S_l/l$ has valuation at least $n$ and vanishes modulo $p^{n+1}$ for $l>h$. Indeed for $l=p$ the denominator loses one digit but $\lceil p/h\rceil\ge3$ when $h>0$. For $p<l<2p$ there is at most one lost digit and again at least three from the power sum. For $l\ge2p$,
$$
 \lfloor(l-2)/P\rfloor+v_p(l)+1 < \lceil l/h\rceil .
$$
Here $2p v_p(l)\le l$ since for $b\ge2$ one has $p^b\ge2pb$. Also $2h\le p-6$. Multiplying the left by $h$ bounds the three terms by $l/2,l/4$ and strictly less than $l/4$. This proves the required strict inequality, and the gap grows linearly. Empty disks need no estimate.

Through degree $h-1$ modulo $p$ the graph is $1+u=(1+z)^\alpha$ in truncated binomial notation. Indeed division of the defining equation by $p$ in degrees below $p$ yields the identity of truncated logarithms. Thus the coefficient multiplying $S_l/(lp^n)$ after reduction is
$$
 w^i(1-w)^{b-p}\binom{i-1+b\alpha}{l-1},
 \qquad 1\le l\le h,\qquad
 \alpha=\begin{cases}w&p\equiv5\bmod6,\\1-w&p\equiv1\bmod6.\end{cases} \tag{4}
$$
Use the two components in the basis $1,w$ of $\mathbb F_p[w]/(w^2-w+1)$ as columns. The sum over the two geometric centers is recovered by pairing against the two corresponding power sums. The matrix of evaluations of $1,w$ at the two distinct roots is invertible, so vanishing of both resulting unknowns forces both power sums to vanish. This applies also to the split algebra. The argument only uses $h\le d/2$.

## The finite rank certificates

Take an $I_r$-indexed vector for each cusp column, with the one entry at the indicated index in the appropriate cyclic order and with the sign above. Use (4) for the two columns of each sixth-root order. In every block apply the inverse of the matrix $(C_i i^k)_{i\in I_r,\,-1\le k\le g-2}$ and keep its first three rows. Stack over the allowed $r$. By (1) the resulting matrix kills the common vector of digits when there are no corrections. Pad the three cusp lengths to $d,\lfloor d/2\rfloor,\lfloor d/3\rfloor$, and each sixth-root length to $\lfloor d/2\rfloor$. All these matrices have full column rank.

| $p$ | Nonstandard orbit sizes | Rows | Columns and rank | Upper endpoints in the large-cusp test |
|---:|:---|---:|---:|:---|
| 11 | 6 | 27 | 12 | none |
| 13 | 6 | 27 | 12 | none |
| 17 | 6, 6 | 45 | 29 | 11 |
| 19 | 12 | 45 | 29 | 11 |
| 23 | 18 | 63 | 46 | 17 |
| 29 | 24 | 81 | 63 | 23 |
| 31 | 6, 18 | 81 | 63 | 23 |
| 41 | 18, 18 | 117 | 97 | 28, 35 |
| 43 | 6, 6, 24 | 117 | 97 | 35 |
| 47 | 6, 36 | 135 | 114 | 32, 41 |
| 53 | 6, 42 | 153 | 131 | 37, 47 |
| 61 | 6, 6, 12, 12, 18 | 171 | 148 | 42, 53 |
| 71 | 6, 12, 24, 24 | 207 | 182 | 50, 58, 65 |
| 73 | 18, 24, 24 | 207 | 182 | 51, 65 |
| 89 | 36, 48 | 261 | 233 | 64, 74, 83 |
| 97 | 6, 6, 6, 30, 42 | 279 | 250 | 69, 79, 89 |
| 107 | 12, 12, 78 | 315 | 284 | 77, 89, 101 |
| 109 | 6, 18, 78 | 315 | 284 | 78, 90, 101 |
| 113 | 6, 48, 54 | 333 | 301 | 82, 95, 107 |
| 127 | 6, 114 | 369 | 335 | 91, 105, 119 |
| 139 | 132 | 405 | 369 | 100, 116, 124, 131 |
| 181 | 174 | 531 | 488 | 132, 153, 163, 173 |

For the remaining case $n=1$ and $m>g$ at the first cusp, take consecutive inclusive intervals $[L,H]$ from $g+1$ through $d$ with the indicated upper endpoints. Suppose $L\le m\le H$. Use only the first $H$ ordinary columns of that cusp since larger indices have zero digit. The other cusps need at most $d-L$ and $\lfloor(d-L)/2\rfloor$ columns, and each sixth-root point needs at most $\lfloor(d-L)/2\rfloor$. Indeed at least $m$ conjugates already occur at the first cusp. Append for each $j\ge1$ and $1\le a\le H-j(p-H)$ the first-cusp column at $a$ multiplied in each $r$-block by $(ra)^j$. By (3) this accounts for all terms.

The test is that deleting ordinary columns $L$ through $H$ of the first cusp drops the rank by exactly $H-L+1$. Equivalently every kernel vector has zero entries in those positions. For example, at 29 the expanded matrix has 76 columns, rank 74 and rank 65 after deletion. At 181 the last interval gives 1,979 columns, rank 519 and rank 509 after deletion. The drop forces the digit at $m$ to vanish, a contradiction. Allowing separate unknowns for every correction is harmless because the ordinary digit at $m$ is compulsory.

Thus (1) rules out the large-cusp case, and the full-column-rank test in all other cases forces every digit to vanish. The Newton congruences would make all the nonconstant coefficients divisible by $p^{n+1}$, contradicting the choice of $n$. Hence $D=D_0$.

## Passing from the five points to the whole Fermat curve

The [specialization theorem](../cyclotomic-reduction/exponent-orbits.md) implies that any other reduction consumes at least one entire orbit under Frobenius and coordinate permutations. Here the other roots are those of the reduction of
$$
 \frac{T^p+(1-T)^p-1}{p\,T(T-1)(T^2-T+1)^\epsilon},
 \qquad \epsilon=1\ (p\equiv5\bmod6),\quad
 \epsilon=2\ (p\equiv1\bmod6).
$$
The certificate checks regularity using the Bernoulli recurrence, squarefreeness and disjointness from the removed roots. It groups the irreducible factors using $T\mapsto 1-T,1/T$. This gives the sizes in the table. An orbit containing any nonstandard residue in the seven single-orbit rows has degree at least $d+1$. Combined with the logarithm calculation, this excludes every non-torsion point through degree $d$. The displayed polynomial in characteristic zero has degree $d+1$. Any root gives a point on $X+Y+Z=0$, and none is a cusp or a torsion point. Indeed two complex units on the circle summing to one must be the removed sixth-root pair. This proves the matching upper bound and irreducibility in those rows. With several orbits the argument gives only the smallest orbit size as a lower bound. It does not show that this size occurs in characteristic zero.

## Verification and limits

Run `python certificate.py` with python-flint. It constructs the matrices and recursively subdivides an interval only if needed. [The independent implementation at 29](independent29.py) uses the Python standard library, solves the original divided equation for $y$ through degree ten, eliminates the allowed subspace directly, and tests each possible large index separately. Run `python independent29.py` and `python compare29.py`. The latter uses python-flint and checks all 27 row spaces after the parameter and basis changes.

[FirstDigit.lean](FirstDigit.lean) checks the argument with three consecutive forbidden depths in a filtered group and several of the inequalities controlling integrated terms. From the pinned project in `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/FirstDigit.lean`. The arithmetic geometry and analytic integration are manuscript proofs. The finite matrices are checked by the programs. The method as given requires regularity, suitable ranks for these matrices and control of nonstandard orbits. Those conditions have not been established for general $p$.
