# Eventual exact degree

An [individual bound for the different of each critical field](plane-critical-different.md) controls wild ramification as well as tame ramification. It uses two integral coordinates and a Jacobian, with a [Lean proof of the different inclusion](PlaneBezoutian.lean).

The [fixed symmetric conic](fixed-symmetric-conic.md) has an exact unconditional minimum for every prime exponent, with the [other members of its pencil](symmetric-pencil.md) controlled at the exponent prime. The [line-arrangement bound](line-arrangements.md) treats singular reductions, including repeated lines and nodes on the distinguished line.

The [moving-parameter theorem](moving-symmetric-conics.md) rules out small points unconditionally on every symmetric conic with integer parameter of absolute value at most $p^{6/5}$ for all sufficiently large primes, including the exceptional congruence class.

The manuscript assumes the two all-fields inequalities in the supplied relative abc statement. Its starting discriminant bound uses the companion [asymptotic minimum](../asymptotic/fermat-asymptotic.pdf) and [line-irreducibility](../line-irreducibility/fermat-lines.pdf) arguments. The [finite-threshold proof](finite-threshold.md) gives the conditional formula for every prime $p\ge2^{2^{393226}}$. It includes an exact local ramification criterion, a finite discriminant comparison, and an explicit reduction to curves of degree at most four. Values at the other primes remain to be classified.

The [interpolation proof](critical-interpolation.md) supplies the uniform critical-height estimate for arbitrary bounded-degree auxiliary curves with nonconstant coordinate functions and ratio. Its finite check includes two distinct critical points with the same ratio contributing to the same field discriminant. Two direct calculations cover [diagonal powers and reciprocals](diagonal-critical-heights.md) and [sections given by a rational function](ratio-sampling.md).

The original argument transfers divisibility at a root-of-unity slice to a critical point of the Fermat power sum and then forces tame quadratic ramification in a field of definition of a Fermat point. The [critical-height theorem](critical-height.md) now supplies the first height estimate unconditionally. The [revised threshold](critical-cutoff.md) uses the resulting stronger discriminant bound and gives $2^{2^{327690}}$ under the two supplied inequalities.

From this directory, the example calculations run with Python and SymPy.

```sh
python check_disks.py
```

From the pinned environment in `../thirteen/lean`, run the following.

```sh
lake env lean ../../conic-exclusion/ConicIdentities.lean
lake env lean ../../conic-exclusion/FiniteConic.lean
lake env lean ../../conic-exclusion/CriticalDisk.lean
lake env lean ../../conic-exclusion/FieldDiscriminant.lean
```

The Lean declarations cover the derivative and critical-value algebra, the simple-prime weight inequality, and the final numerical gap. Lean also checks the Eisenstein criterion for the prepared local polynomial and the passage from local contact orders at distinct closed chart points to the absolute discriminant of their common point field. The proof constructs the field primes, preserves their residue fields and distinguishes different reductions. The smooth-chart hypotheses, height estimates and application to the Fermat curve remain manuscript arguments pending independent review. [Local ring and field identification](finite-threshold.md#the-local-ring-of-the-point-itself)

## A finite error bound for the conic specialization step

Let $f(X,Y)=a(Y)X^2+b(Y)X+c(Y)$ be primitive over $\mathbb Z$, of degree at most two in each variable. Assume the three coefficient polynomials have no common complex zero. Let $H\ge1$ be the maximum absolute integer coefficient, $m(f)$ its logarithmic Mahler measure and $M\ge3$ a prime. Define $T_M$ to be the sum of the absolute logarithmic heights of the finite roots of $f(X,\zeta)$, with multiplicities, over all $M$th roots of unity $\zeta$. Then

$$
\left|\frac{T_M}{M}-m(f)\right|
\le \frac{96\log(13H)}{M}.
$$

This estimate is unconditional. It applies to moving conics and gives a single quantitative substitute for the two limiting arguments in the horizontal-fiber step of the PDF. The [finite argument](finite-threshold.md) combines it with explicit bounds for the other errors.

**The archimedean estimate.** Write $g(\theta)=m_X(f(X,e^{i\theta}))$, with $m_X$ the logarithmic measure in one variable. It is continuous, including at degree drops, by continuity of homogeneous Mahler measure away from the zero polynomial. Its mean is $m(f)$. We bound its total variation by $24(\max g-\min g)$.

For $y=e^{i\theta}$ use stars for complex conjugation, given by $y\mapsto y^{-1}$ on coefficient polynomials. Set $d=ac$. If $a\ne0$ and $r_1,r_2$ are the roots in $X$, the numbers $a r_i$ have polynomial $Z^2+bZ+d$. By Jensen's formula the exponential of $g$ is either $|a|$, $|c|$, or $|a r_i|$, according to how many roots have modulus greater than one. When $a=0$, the linear or constant formula gives $\max(|b|,|c|)$. In each case $s=\exp(2g)$ is a root of

$$
(s-aa^*)(s-cc^*)\left[s^4-bb^*s^3+
(b^2d^*+d(b^*)^2-2dd^*)s^2-bb^*dd^*s+d^2(d^*)^2\right].
$$

The quartic lists the four products of the roots of $Z^2+bZ+d$ with the roots of its conjugate. Its factorization is checked in [Lean](ConicIdentities.lean). The whole expression is monic in $s$, and each Laurent exponent of $y$ is between $-12$ and $12$. After multiplication by $y^{12}$, any fixed level therefore has at most 24 preimages on $[0,2\pi)$, apart from finitely many levels where the polynomial vanishes identically in $y$. The latter levels are finite since evaluation at $y=1$ is monic in $s$. To bound variation, take any partition and express the sum of the absolute successive differences of $g$ as an integral over the real levels crossed. Apart from finitely many exceptional levels and partition endpoint values, each crossing requires a distinct preimage. This proves the variation estimate. The difference between the sum of the $M$ equally spaced evaluations and $M$ times the circle mean is at most the total variation, by integrating the oscillation on each grid arc.

**Size of the coefficient polynomials.** There are integral polynomials $A_i$ with $A_1a+A_2b+A_3c=D\ne0$ constant, $|D|\le24(3H)^4$, and $S=\sum_i\|A_i\|_1\le48(3H)^3$, where the norm sums the absolute coefficients. If a nonzero coefficient polynomial is constant we may use it as $D$. Otherwise choose a nonzero polynomial among the three as $a_0$, and write the others as $b_0,c_0$. Each of the at most two roots of $a_0$ forbids at most one choice of $j$ for which $b_0+jc_0$ vanishes there. Choose $j\in\{0,1,2\}$ avoiding both. If this combination is constant it gives the desired identity directly. Otherwise the Sylvester determinant of $a_0,b_0+jc_0$ gives a nonzero integer $D$. Its size is at most four and its entries have absolute value at most $3H$. The adjugate gives Bézout multipliers of degree at most one with coefficients of size at most $6(3H)^3$. Expanding the combination gives the asserted bound on $S$.

On the circle the maximum of $|a|,|b|,|c|$ lies between $|D|/S$ and $3H$. The exponential Mahler measure of a quadratic lies between half its maximum coefficient and the sum of its absolute coefficients. Thus the total archimedean error is at most $24\log(18HS/|D|)$.

**Finite places.** For the splitting field of $Y^M-1$ use absolute values and local weights normalized for absolute height. At each finite place the specialized Gauss norms are at most one and at least $|D|_v$. Let $\delta_v$ be the minimum pairwise distance between distinct $M$th roots. If three specializations had Gauss norm strictly less than $\delta_v^3$, Vandermonde interpolation at those three roots would make every coefficient of $f$ strictly smaller than one there, contradicting primitivity. The total finite loss is thus bounded by $2\log|D|+3M\sum_v -n_v\log\delta_v$, with $n_v$ the normalized local weights. Away from $M$ the roots reduce distinctly. Above the prime $M$ all nonzero pairwise differences have absolute value $|M|_v^{1/(M-1)}$, by the cyclotomic polynomial at one. If $M$ does not divide $D$, all specialized Gauss norms above $M$ equal one by the Bézout identity. Hence the loss is bounded by $2\log|D|+3M\mathbf 1_{M\mid D}\log M/(M-1)\le (13/2)\log|D|$.

By the product formula for the leading coefficients of the individual specializations, their normalized local measures sum to $T_M$, including fibers of lower degree. Adding the two errors gives at most $24\log(18HS)$, since $13/2<24$. Finally $18HS\le23328 H^4\le(13H)^4$, which proves the bound. In particular $H\le4\exp(m(f))$ by applying the univariate coefficient inequalities first in $X$ and then in $Y$. For every known positive lower bound on $m(f)$, one can now select a common sample size with any prescribed relative error. The variation argument and the finite-place estimate are manuscript proofs.

**A family attaining the order of the error.** For $f_H(X,Y)=HX^2+Y-1$ and any integer $H\ge2$, Jensen gives $m(f_H)=\log H$. In each fiber the sum of the two root heights is $h((1-\zeta)/H)$, since $h(\alpha^2)=2h(\alpha)$. This is zero at $\zeta=1$. At the other $M$th roots all archimedean absolute values of $(1-\zeta)/H$ are at most one. Its denominator contributes $\log H$ to the height, less $\log M/(M-1)$ precisely when $M\mid H$, by the cyclotomic valuation of $1-\zeta$. Consequently

$$
M m(f_H)-T_M=\log H+\mathbf 1_{M\mid H}\log M.
$$

These smooth projective conics show that a uniform estimate must allow a loss on the order of $\log H/M$ for the average.

### Curves of any fixed bidegree

The same argument gives $|T_M/M-m(f)|\le C_{r,s}(1+\log H)/M$ for integral primitive $f$ of bidegree at most $(r,s)$, with no common complex zero of its coefficient polynomials in $X$, and any prime $M>s$. The constant is effective and independent of the coefficients. Here are the changes needed for the proof.

Take $r$ to be the actual $X$-degree, $a$ its leading coefficient, and $C$ the companion matrix over $\mathbb Q(Y)$ of the monic polynomial $f/a$. The entries of $A=aC$ are polynomials of degree at most $s$. For each $1\le k\le r$ form the determinant
$$
\det\left((aa^*)^{k-1} Z I-(\wedge^k A)\otimes(\wedge^k A^*)\right),
$$
where the star replaces $Y$ by $Y^{-1}$ entrywise. Take the product of these determinants and $Z-aa^*$. Jensen's formula puts $Z=\exp(2g)$ among the roots: choose the subset of roots of $f$ outside the unit circle and the corresponding subset of their conjugates. Eigenvalues of the $k$th exterior power are products of $k$ eigenvalues, counted with multiplicity. The identity extends through zeros of $a$ by continuity. At any point of the unit circle where $a\ne0$ the product has nonzero leading coefficient in $Z$. Every Laurent exponent in $Y$ has absolute value at most $s(1+\sum_{k=1}^r k\binom{r}{k}^2)$. The level-crossing proof above therefore bounds the variation by a constant depending only on the bidegree times the range of $g$.

For a Bézout identity choose a nonzero coefficient polynomial $a_0$ and label the others $b_0,\ldots,b_{r-1}$. At each of the at most $s$ roots of $a_0$, the polynomial $\sum b_i j^i$ in $j$ is nonzero and forbids at most $r-1$ choices. Some integer $0\le j\le s(r-1)$ therefore makes the combination coprime to $a_0$. The constant case is immediate; otherwise apply the Sylvester construction of size at most $2s$. It gives $\log |D|,\log S\ll_{r,s}1+\log H$ with computable constants. The univariate coefficient inequalities now bound the range of $g$ by $O_{r,s}(1+\log H)$. For the finite places interpolate at $s+1$ nodes. At most $s$ specializations can have Gauss norm less than $\delta_v^{s(s+1)/2}$. As before the place above $M$ contributes only if $M\mid D$, in which case $M\log M/(M-1)\le2\log|D|$. The total finite loss is also $O_{r,s}(1+\log H)$. If either bidegree is zero, the hypotheses give either a constant primitive polynomial in $Y$ alone, or a fixed univariate polynomial in $X$; the identity for $T_M$ then holds exactly.

### One sample prime for the Fermat argument

In the manuscript's open conic locus one may take the horizontal slice order to be **$M=17011$** for every candidate conic of positive Mahler measure and every exponent $p>3$. The [explicit bound for the Fermat exponent](finite-threshold.md) also uses the slope-two inequality and a height bound for multiplicatively independent coordinates.

First, for a primitive integral polynomial of total degree at most two, either $m=0$ or $m>1/4$. To see this, take reciprocity up to sign and a Laurent monomial under simultaneous inversion. For a nonreciprocal polynomial, $f(X,X^n)$ stays nonreciprocal after removing powers of $X$ for all sufficiently large $n$. Indeed the exponent map is injective on the support and its reflection for large $n$; the largest and smallest projected exponents come from fixed vertices. A nonreciprocal integral polynomial of nonzero constant term has Mahler measure at least $\log\theta$, where $\theta$ is the real root of $z^3-z-1$. This follows from Smyth's theorem on a nonreciprocal irreducible factor, or the leading coefficient bound for a nonmonic factor. Pass to the limit by Lawton's theorem. Here $\theta>13/10$ and $\log(13/10)\ge6/23>1/4$. [Smyth](https://doi.org/10.1112/blms/3.2.169) · [Lawton](https://doi.org/10.1016/0022-314X%2883%2990063-X)

For a reciprocal polynomial with one-dimensional support the measure is that of an integral reciprocal polynomial of degree at most two, by a monomial substitution and invariance of circle measure. If its leading coefficient has absolute value one, positive measure requires a reciprocal quadratic with middle coefficient of absolute value at least three, giving exponential measure at least $(3+\sqrt5)/2$. Otherwise the leading coefficient already gives exponential measure at least two. Constant and monomial cases are immediate. For two-dimensional support, the six lattice points $i,j\ge0$, $i+j\le2$ admit only three centrally symmetric subsets of full dimension. Their centers are $(1/2,1/2),(1/2,1),(1,1/2)$, each with exactly two opposite pairs. Each is a unimodular parallelogram. After a monomial change of variables and removal of a Laurent monomial the polynomial has the form $a+bX+\epsilon bY+\epsilon aXY$, $\epsilon=\pm1$. The constant and linear coefficients in $X$ have equal modulus for $|Y|=1$. Jensen therefore gives $m=\log\max(|a|,|b|)$, establishing the gap in every case.

Second, the set of bad horizontal fibers in the manuscript has size at most 26. The equation $xy f_x f_y S(x f_x+y f_y)=0$ has degree at most ten, and the manuscript's open-locus hypotheses exclude a common component. Bézout bounds the omitted affine points by 20. Degree drops and repeated roots cost at most six more fibers, from the leading coefficient and the discriminant in $X$ (for a generically linear equation only the leading coefficient is needed). Every specialized polynomial has total root height at most $\log(9H)$ by the local Gauss and archimedean bounds above and the product formula. Consequently the surviving set $\mathcal B$ satisfies
$$
\sum_{P\in\mathcal B}h(x_P)\ge M m-122\log(13H).
$$
Since $H\le4e^m$ and $\log52<4$, any prime $M\ge1000(1+4/m)$ gives $\sum_{P\in\mathcal B}h(x_P)/(Mm)\ge1-122/1000$. The lower bound $m>1/4$ permits the fixed prime 17011. Substitution in the manuscript's final discriminant inequality gives a limiting lower coefficient at least $(18/25)(1-122/1000)-(8/5)\log2/(17011/4)>0.63$, against the proposed upper coefficient $0.50$. This removes the outer limit in the sample order. The lower bound still invokes both global ramification comparisons of the manuscript and still takes a limit in $p$. [Lean checks of the centers, primality, and rational margin](ConicIdentities.lean)
