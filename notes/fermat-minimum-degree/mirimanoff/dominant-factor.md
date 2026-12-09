# A dominant factor on the Fermat line

For a prime $p\ge11$, let $R_p$ be the monic polynomial obtained from
$$
P_p(X)=\frac{X^p+(1-X)^p-1}{p}
$$
by removing $X(X-1)$ and $(X^2-X+1)^b$, with $b=1$ for $p\equiv5\bmod6$ and $b=2$ for $p\equiv1\bmod6$. Its degree is $p-5$ or $p-7$. Divisibility of the intermediate binomial coefficients by $p$ gives integrality. Differentiation gives the stated multiplicities and shows that all other roots are simple. Indeed at a multiple root $x$, the ratio $\zeta=x/(1-x)$ satisfies $\zeta^{p-1}=1$ and $(1+\zeta)^{p-1}=1$. Thus both $\zeta$ and $1+\zeta$ have modulus one, which forces $\zeta$ to be a primitive cube root. The irreducibility of this residual polynomial over $\mathbb Q$ at every prime in this range is Mirimanoff's question. [Nanninga, §1](https://doi.org/10.1017/S1446788712000195)

**Conditional theorem, proof draft.** Write $d_*(p)$ for the largest degree of a rational irreducible factor of $R_p$.

1. Assume the supplied radical-slope-one bounds just for the values $(1+\zeta)^{p-1}$ in $\mathbb Q(\mu_{p-1})$, omitting values zero and one. Then $d_*(p)/p\longrightarrow1$.
2. In addition assume a fixed bound $h(u)\le B\Delta_K+C(1+\log[K:\mathbb Q])^E$, with $B>0$, whenever $u,1-u$ are global units in a number field $K$. Then $R_p$ is irreducible for every sufficiently large prime. This unit bound need only hold at $u=x^p$ and $(1-x)^p$ for roots $x$ of $R_p$ in $K=\mathbb Q(x)$.

Both hypotheses follow from the supplied slope-one statement by restriction. In the second one the radical is zero. This gives an eventual form of Mirimanoff's conjecture using a single part of the supplied relative $abc$ input. The threshold remains asymptotic in this argument. The deductions below do not require the classification of points away from the line. [Supplied formulation and two-slope argument](../line-irreducibility/fermat-lines.pdf)

## An upper bound that detects an unbalanced factorization

Use logarithmic absolute heights, write $\eta(x)=h([1:x:1-x])$, and put
$$
A=m(X+Y-1)=\frac1{2\pi}\int_0^{2\pi}\log^+|1-e^{i\theta}|\,d\theta>0.
$$
The equality is Jensen's formula in $Y$. A root $x$ of a monic factor $f$ of $R_p$ and $1-x$ are algebraic integers. The Fermat equation gives $\eta(x)\le h(x)+(\log2)/p$. On the unit circle $|P_p(X)|\le(3/p)\max(1,|1-X|)^p$. Jensen's formula for the monic factors, with $d_i=\deg f_i$ and one root $x_i$ per factor, gives
$$
\sum_i d_i\eta(x_i)\le pA+\log 6.
$$

Here is a direct determinant estimate, including the term needed to detect a small complementary factor. For a degree-$d$ monic factor $f$ evaluate the $N=d(d+1)/2$ monomials $X^aY^b$ of degree at most $d-1$ at $(x,1-x)$ under all $d$ embeddings. The integral relations are exactly the $N-d$ monomial multiples of $X+Y-1$ through this degree. Substitution $Y=1-X$ identifies the quotient with the free lattice on $1,X,\ldots,X^{d-1}$, since the minimal polynomial of $x$ has degree $d$. Completing the relations by those monomials is therefore unimodular. The corresponding $d$-row minor is the Vandermonde on the conjugates, whose squared absolute determinant is $|\operatorname{disc} f|$.

The covolume of the relation lattice is at least $\exp((N-d)A)$. In lexicographic order each Gram–Schmidt residual is $(X+Y-1)Q$ with leading coefficient one in $Q$. Iterated Jensen gives $m(Q)\ge0$ for a polynomial with lex-leading coefficient one. Parseval and Jensen bound the coefficient Euclidean norm below by the exponential of the logarithmic Mahler measure. If $V$ is the full evaluation matrix, the Gram determinant $\det(VV^*)$ is $|\operatorname{disc} f|$ times the squared relation covolume, by the unimodular completion. Each row has squared norm at most $N\max(1,|x|,|1-x|)^{2(d-1)}$. Hadamard gives the finite inequality
$$
\log|\operatorname{disc} f|
\le 2d(d-1)\eta(x)-d(d-1)A+d\log N.
$$
This proof also covers $d=1$ with an empty relation lattice. [Gram determinant identity in Lean](../conic-exclusion/EmbeddingGram.lean)

Put $\mathcal D=\sum_i\log|\operatorname{disc} f_i|$. Using $d_i\le d_*$ in the positive height terms, keeping the largest term of $\sum_i d_i^2$, and using $\sum_i d_i\le p$, we get
$$
\frac{\mathcal D}{p^2A}\le 1-\left(1-\frac{d_*}{p}\right)^2
       +O\!\left(\frac{\log p}{p}\right).
$$
The constant is absolute. In particular this upper bound applies to a factorization with any number of factors of very different sizes. [Finite inequality in Lean](DominantFactor.lean)

## A lower bound from cyclotomic critical values

Set $n=p-1$ and $K=\mathbb Q(\mu_n)$. Discard the rational primes dividing $6pn$. For $\zeta\in\mu_n$ let $J_\zeta$ count the remaining places with valuation exactly one on $w-1$, where $w=(1+\zeta)^n$, using weight $\log N\mathfrak q/[K:\mathbb Q]$. Set $J_\zeta=0$ if $w=0,1$. Then $\mathcal D\ge\sum_\zeta J_\zeta$. There is a direct proof of this inequality using polynomial discriminants. Fix a place $\mathfrak q$ above a retained prime $q$ in $K$. Its completion is unramified over $\mathbb Q_q$. For every $\zeta$ counted here, $1+\zeta$ is a unit. At $a=\zeta/(1+\zeta)$ the section $F(X)=X^p+(1-X)^p-1$ satisfies
$$
 F(a)=w^{-1}-1,\qquad F'(a)=0,\qquad v_{\mathfrak q}(F(a))=1 .
$$
Distinct counted $\zeta$ give distinct residues $a$ because $q\nmid p-1$. Factor $F$ into the standard factors and the monic rational irreducible factors of $R_p$, with repetitions and the unit scalar $p$. Exactly one factor $g$ vanishes at $a$ modulo $\mathfrak q$, since two vanishing factors would give valuation at least two. Differentiation gives $g'(a)=0$ modulo $\mathfrak q$ as well. Neither linear standard factor nor $X^2-X+1$ can qualify, since each is separable at $q\nmid6$. Hence each counted center belongs to a unique residual factor.

If $r_g$ distinct centers belong to $g$, then $q^{r_g}$ divides $\operatorname{disc}g$. To see this, work over an unramified extension with enough residue elements to extend these centers to $2\deg g-1$ distinct nodes. The valuation of every rational integer is unchanged. For monic $g$, the determinant of the Sylvester matrix of $g,g'$ is its discriminant up to sign. The columns represent shifts of $g$ or $g'$. Left multiplication by the Vandermonde matrix evaluates these columns at the nodes. Its determinant is a unit, and all entries in each of the $r_g$ selected rows are divisible by $q$. Factoring $q$ from each row gives the claimed divisibility, including when several centers belong to the same factor. The [Lean proof](CriticalFactors.lean) treats the derivative test and this resultant bound. This uses polynomial discriminants on the distinguished line. The whole-curve argument below requires separate estimates for field discriminants.

Summing $r_g$ over the residual factors gives the number of counted $\zeta$ at $\mathfrak q$. Multiply by $\log N\mathfrak q/[K:\mathbb Q]$ and sum over the places above $q$. Since $q$ is unramified, these weights sum to $\log q$. Summing over $q$ gives $\mathcal D\ge\sum_\zeta J_\zeta$.

At any fixed slope $1+\epsilon$ furnished by the input, let $B_\epsilon,C_\epsilon,E_\epsilon$ be its constants. The cyclotomic field has degree at most $n$ and log root discriminant at most $\log n$. The support of $1+\zeta$ has normalized weight at most $2\log2$ when it is nonzero, and the discarded rational primes have weight $O(\log p)$. The radical bound applied to $w$ shows that the good weight $R$ of positive valuations of $w-1$ is at least $h(w)/(1+\epsilon)-O_\epsilon((1+\log p)^{\max(1,E_\epsilon)})$. The multiplicity-weighted total is at most $h(w)+\log 2$ by the product formula. Counting single valuations by twice $R$ minus this total gives
$$
J_\zeta\ \ge\ \left(\frac{2}{1+\epsilon}-1\right)n h(1+\zeta)
                -O_\epsilon((1+\log p)^{\max(1,E_\epsilon)}).
$$
For $1+\zeta=0$ use $h(0)=0$; for $w=1$ the height is also zero. Galois permutes $\mu_n$, so $\sum_\zeta h(1+\zeta)$ is the sum of $\log^+|1+\zeta|$ on that set. Dividing by $n$ gives a Riemann sum tending to $A$. Consequently
$$
\liminf_{p\to\infty}\frac{\mathcal D}{p^2 A}\ \ge\ \frac{2}{1+\epsilon}-1.
$$
Together with the upper bound this gives $\limsup (1-d_*/p)\le\sqrt{2\epsilon/(1+\epsilon)}$ at each supplied slope. Sending $\epsilon$ to zero *after* taking the prime limit proves the first assertion. For example, even the single slope $101/100$ gives $\liminf d_*/p\ge1-\sqrt{2/101}$ with only these cyclotomic inputs.

The [linear discriminant budget](../conic-exclusion/odd-critical-values.md#a-linear-bound-in-the-largest-orbit) sharpens this to $\liminf d_*/p\ge(1-\epsilon)/(1+\epsilon)$, or $99/101$ at slope $101/100$, using the positive height margin from the sixfold symmetry.

The [three-adic factor calculation](small-factors.md) gives unconditional classifications of the low-degree factors across all prime exponents. It uses the [Newton polygon at prime powers](invariant-newton.md) to control norms.

## Excluding a complementary factor

Every residual root $x$ and its complement $1-x$ are units. Indeed $P_p'(0)=-1$, $P_p'(1)=1$, and the removed quadratic evaluates to one at both endpoints, so $|R_p(0)|=|R_p(1)|=1$. There is an elementary uniform gap $h(x)+h(1-x)\ge c=\log(3/2)/36$ at every residual root. For an embedding sending $x$ to $z$, let $M$ be the product of $\max(1,a)\max(1,1/a)$ for $a=|z|,|1-z|$. If $M\le11/10$, both moduli belong to $[10/11,11/10]$. The identity $z^2-z+1=z(|z|^2-|1-z|^2)+1-|z|^2$ bounds its modulus by $(11/10)(121/100-100/121)+21/100<2/3$. Otherwise use $|z^2-z+1|\le3M^2$ and $(11/10)^{16}>9/2$. In either case $(3/2)|z^2-z+1|\le M^{18}$. The norm of the nonzero algebraic integer $x^2-x+1$ has absolute value at least one. The product of the $M$ over all embeddings has logarithm $2d(h(x)+h(1-x))$, since both coordinates are units. Multiplication gives the stated gap. The [Lean proof](UnitHeightGap.lean) proves this bound for all integral $x$ outside $0,1$ and the primitive sixth roots, using Mathlib's field-degree normalization. A stronger gap is due to [Zagier, Theorem 1](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2152970/fulltext.pdf).

Choose $z$ from $x,1-x$ with $h(z)\ge c/2$. Both generate the same field $L$ of degree $d$. The field discriminant divides that of the monic minimal polynomial. Applying Hadamard to $1,z,\ldots,z^{d-1}$ gives
$$
\Delta_L=\frac{\log|\operatorname{Disc}L|}{d}\le2(d-1)h(z)+\log d .
$$
Apply the fixed unit bound to $z^p$, using $1-z^p=(1-z)^p$. Uniformly over all residual factors, since $d\le p$, we obtain $p\le2B(d-1)+O((1+\log p)^{\max(1,E)})$. In particular $\liminf d/p\ge1/(2B)$ along every sequence of factors with $p\to\infty$. A complementary factor to $d_*(p)=p-o(p)$ would have degree $o(p)$, a contradiction. This proves the conditional eventual irreducibility in the manuscript argument.

The [uniform unit degree theorem in Lean](LineUnitDegree.lean) combines the height gap with the actual supplied all-fields proposition. Write $d=[K:\mathbb Q]$ and assume $K=\mathbb Q(x)$ for an integral unit $x$ on the line with $1-x$ a unit and $x^2-x+1\ne0$. For every fixed slope instance $(A,B,C,E)$ with $B\ge0$, Lean gives
$$
 (p-2B(d-1))\log(3/2)\le72\big(2B\log d+C(1+\log d)^E\big).
$$
Indeed both powers have zero radical. Bound the discriminant using $x$ as generator and apply the height inequality to whichever of $x,1-x$ has larger height. This avoids changing the power basis. The formal theorem also takes the limit uniformly over fields and generators with $d\le p$. At a fixed $B>0$ every such sequence has $\liminf d/p\ge1/(2B)$. The final theorem is stated directly for every number field $K$ and every solution $x^p+(1-x)^p=1$ outside $0,1$ and the primitive sixth roots. For any fixed $c<1/4$, the supplied relative $abc$ statement gives $[K:\mathbb Q]\ge 1+cp$ for all sufficiently large prime $p$, using only its slope-two part. Lean derives integrality and unit status from the binomial equation. The polynomial $((1+T)^p-1-T^p)/(pT)$ is monic with constant term one and vanishes at $-x$ and $-(1-x)$. The proof applies the estimate in $\mathbb Q(x)$ and uses $[\mathbb Q(x):\mathbb Q]\le[K:\mathbb Q]$. These bounds exclude all complementary factors of degree $o(p)$ once an independent argument has supplied the dominant factor.

The full conjecture still asks for every prime. A uniform exclusion of the remaining exponents, or a factor at a specific exception, would go beyond this asymptotic argument. Lean checks the determinant budget, the integral-generator discriminant bound, the height gap and the unit-factor degree budget. The [cyclotomic prime count](CriticalPrimeWeight.lean) now proves the exact finite height sum, the lower bound for the actual critical-prime weight at each fixed slope, and the normalized comparison with a rational integer given its local orders. The [alternative determinant proof](line-determinant.md) supplies a short route to eventual irreducibility. The [integral critical-point proof](CriticalSpecialization.lean) connects the lower bound to the actual two integer polynomial discriminants after distributing the standard roots. The archimedean upper bound for those blocks and the complete implication for $R_p$ are manuscript arguments.

## Consequence for the whole Fermat curve

A separate [interpolation proof](../conic-exclusion/critical-interpolation.md) supplies the height estimate and local discriminant comparison for the bounded-degree auxiliary curves in this reduction.

The [critical-height theorem](../conic-exclusion/critical-height.md) gives a second proof of the critical-height step below using no $abc$ input at the horizontal slices. At fixed radical slope $1+\epsilon$ it improves the lower discriminant coefficient to $(1-\epsilon)/(1+\epsilon)$.

**Conditional theorem, proof draft.** Assume the all-fields radical-slope-one assertion with its degree errors, allowing the coefficient of the log root discriminant to be any finite $B_\epsilon$ at each fixed slope. For every sufficiently large prime $p$, all closed points on $F_p$ of degree at most $p-2$ lie on the distinguished line. The minimum non-torsion degree is $p-5$ for $p\equiv5\bmod6$ and $p-7$ for $p\equiv1\bmod6$. The proof here uses the bounded-degree critical-point and determinant estimates from the companion manuscripts. It supplies an asymptotic conclusion under a weaker hypothesis than the [explicit-cutoff argument](../conic-exclusion/finite-threshold.md).

First fix just one radical slope $s$ and its coefficient $B>0$. For a non-torsion point with $d=[\mathbb Q(x,y):\mathbb Q]\le ap$ for fixed $a$, the Fermat equation gives
$$
p\eta\le B\Delta+4s\eta+O((1+\log d)^E),\qquad \eta=h([1:x:y]).
$$
For multiplicatively independent coordinates the Amoroso–Viada lower bound is $\eta\gg d^{-1/2}(\log(3d))^{-18}$, so the polylogarithmic errors divided by $\eta$ are uniformly $o(p)$. If monomials of degree at most $J$ span the point field, the embedding determinant gives $\Delta\le2J\eta+\log d$. Taking $J=d-1$ proves $d\ge\kappa p$ for all sufficiently large $p$ with a fixed $\kappa>0$ (one may take $\min(1/2,1/(4B))$). For dependent coordinates use $p\mid d$. If the point has $d<p$, it is independent. For its minimal rational plane equation of degree $e$, the complete-intersection argument gives $e=O(\sqrt d)$ and $J\le d/e+2e$. Thus $p\le 2B d/e+o(p)$, which bounds $e$ by a constant independent of the point and $p$. Both determinant bounds and the multiplicative-dependence argument apply without either $abc$ hypothesis. [Degree reductions](../degree-reductions.pdf) · [Monomial spans](../conic-exclusion/finite-threshold.md#reduction-to-degree-at-most-four) · [Amoroso–Viada](https://doi.org/10.4171/CMH/256)

Suppose there were off-line points of degree $d\le p-2$ for arbitrarily large $p$. Discard the known cusps and standard torsion points, and pass to a subsequence with fixed minimal equation degree $e$. Write $F$ for the varying primitive equation and $m=m(F(X,Y,1))$. Arithmetic Bézout gives $pm+e\log3\ge d\eta\gg \sqrt p/(\log p)^{18}$ at the chosen point, so $m>0$. For fixed $e$ all positive such $m$ are bounded away from zero by the coefficient–Mahler bound and finiteness of bounded integer coefficient vectors. If a component of $F$ is a line through a coordinate vertex, all its conjugates pass through that vertex. A coordinate then has degree at most $e$ after permutation and scaling. As $d<p$, the remaining prime-exponent binomial is reducible and has a root in the smaller field. This gives a non-torsion point of degree at most $e$, contrary to the coarse lower bound. We may therefore use the bounded-degree critical-point estimates.

Index the non-torsion orbits by $i$, repeating an orbit according to intersection multiplicity. Put $d_*=\max_i d_i$, $\eta_i=h(P_i)$, and let $\mathcal D$ sum log field discriminants over the **distinct** such orbits. The determinant bound and height budget give
$$
\begin{aligned}
\mathcal D
 &\le \frac{2}{e}\sum_i d_i(d_i\eta_i)-
             \frac{m}{e^2}\sum_i d_i^2+O_e(p(1+m+\log p)),\\
\sum_i d_i\eta_i&\le pm+e\log3,\qquad \sum_i d_i\le ep .
\end{aligned}
$$
Indeed the determinant errors before summation are $O_e(d_i(\eta_i+m+\log(2d_i)))$, and repeating a discriminant can only increase the upper bound. Each $d_i\le ep$ and the coarse bound applies with $a=e$. The same largest-degree estimate as on the line now gives
$$
\frac{\mathcal D}{p^2m}\le
1-\left(1-\frac{d_*}{ep}\right)^2+o_e(1)
$$
uniformly in the coefficients of $F$. [Determinant and arithmetic Bézout bounds](../asymptotic/fermat-asymptotic.pdf)

For clarity, the complementary lower bound approaches one. Apply the two successive reductions of the [bounded-degree proof](../spectrum/fermat-spectrum.pdf) at an arbitrary fixed radical slope $1+\epsilon$. Its first coefficient $9/10$ becomes $1/(1+\epsilon)$ by applying the height bound to $U=(x/y)^{p-1}f_y/f_x$ on each good slice. Its second coefficient $4/5$ becomes $2/(1+\epsilon)-1$ by counting valuation-one places of $x^p+y^p-1$ at the critical lifts. Neither calculation uses a bound on the discriminant coefficient as $\epsilon$ varies. For fixed $e,M,\epsilon$, the critical fields have degree $O_e(p)$ and log root discriminant $O_e(1+m+\log p)$, while the slice fields have degree at most $eM$ and log root discriminant $O_{e,M}(1+m)$. Their errors after normalization are $o(1)$ as $p\to\infty$, apart from the product-formula loss $O_e(1/(Mm))$ from the critical set. The specialization sum divided by $Mm$ is at least $1-O_e(1/M)$, by the fixed-bidegree estimate and removal of $O_e(1)$ fibers of height $O_e(1+m)$. Thus, taking the $p$ limit, then $M$ through primes, gives
$$
\liminf\frac{\mathcal D}{p^2m}\ \ge\
   \frac{1}{1+\epsilon}\left(\frac{2}{1+\epsilon}-1\right).
$$
Here $M$ is fixed in each $p$ limit and $\inf m>0$. Sending $\epsilon$ to zero last proves $d_*/(ep)\to1$. The closed-center discriminant contribution is justified in the [local ring and discriminant argument](../conic-exclusion/finite-threshold.md#the-local-ring-of-the-point-itself). [Uniform specialization at fixed bidegree](../conic-exclusion/README.md#curves-of-any-fixed-bidegree)

All remaining multiplicity has total degree $o(p)$, while every non-torsion orbit has degree at least $\kappa p$. Thus the non-torsion part is just its largest orbit with multiplicity one. For $e\ge2$ its degree exceeds $p$, contradicting the original point. For $e=1$ a rational line distinct from the distinguished line carries at most one rational cusp, with contact one unless the line is its tangent and meets only that cusp. A nonrational cusp spans a coordinate line with its conjugates. The standard quadratic torsion pair spans the distinguished line, and any other torus torsion point has degree at least $2(p-1)$. Hence the non-torsion orbit on the putative line has degree at least $p-1$, again a contradiction. On the distinguished line the preceding irreducibility proof gives the claimed minimum. The finite exceptional primes still require separate arguments.

The two limits can also be organized using just two fixed evaluations of the supplied slope-one statement. Once the coarse slope gives $\kappa$ and an upper bound $e_0$ on the minimal equation degree, choose a second $\epsilon$ with $1-(1-\epsilon)/(1+\epsilon)^2<(\kappa/e_0)^2$. A second orbit costs at least this squared degree fraction in the upper bound. Taking $M$ sufficiently large and then $p$ sufficiently large preserves the strict gap. The [finite-set Lean lemma](DominantFactor.lean) checks that a gap smaller than the square of the minimum factor degree leaves exactly one factor.

### A linear bound on the total degree outside the largest orbit

Keeping the sign of each field discriminant improves the preceding squared-degree test. For each non-torsion orbit, counted with intersection multiplicity, put
$$
 x_i=\frac{d_i}{ep},\qquad t_i=\frac{d_i\eta_i}{pm},\qquad
 D_i=\frac{\log|\operatorname{disc}(K_i)|}{p^2m}.
$$
Let $x_*=\max_i x_i$ and $S=\sum_i x_i\le1$. The [individual determinant estimate](../asymptotic/fermat-asymptotic.tex) gives $0\le D_i\le x_i(2t_i-x_i+u_i)$, with $u_i=O_e((\eta_i+m+\log(2d_i))/(pm))$. For fixed $e$, the coarse degree bound $d_i\ge\kappa p$ and the height budget imply $\eta_i=O_e(m)$ and bound the number of summands. Since $m$ is bounded away from zero, $\sum_i|u_i|=o_e(1)$ uniformly even when the coefficients of the auxiliary curve vary. Also $\sum_i t_i\le1+o_e(1)$.

Each bracket is nonnegative because $D_i\ge0$ and $x_i>0$. Thus $\sum_iD_i\le x_*(2-S)+o_e(1)$. The identity
$$
      x_*(2-S)+(S-x_*)=1-(1-x_*)(1-S)
$$
gives the bound
$$
    \frac{\mathcal D}{p^2m}+\sum_{i\ne *}\frac{d_i}{ep}\le1+o_e(1).
$$
Here one occurrence of a largest orbit is removed, and $\mathcal D$ counts distinct orbits, so its value can only decrease when repetitions are dropped. The [finite inequality in Lean](DominantFactor.lean) retains an explicit aggregate error. The coefficient of the complementary degree is sharp for these numerical hypotheses alone. For $0<a\le1/2$, take shares $(1-a,a)$, heights $(t_1,t_2)=(1-a/2,a/2)$, and discriminant contributions $(1-a,0)$.

Consequently a critical-field lower bound $\mathcal D/(p^2m)\ge 1-\delta-o_e(1)$ leaves at most $(\delta+o_e(1))ep$ non-torsion degree outside a single orbit. In the slope-one argument it now suffices that
$$
  1-\frac{1-\epsilon}{(1+\epsilon)^2}<\frac{\kappa}{e_0}.
$$
This uses the manuscript's critical-field lower bound and coarse degree bound. The improvement is in the discriminant accuracy sufficient to exclude a second orbit. A uniform lower bound on actual ramification and a treatment of the remaining finite primes are still needed for the all-prime classification.

### A sufficient discriminant bound independent of the auxiliary degree

Keep one fixed all-fields height inequality whose coefficient of the log root discriminant is $B>0$. The pointwise bound $p\eta_i\le B\Delta_{K_i}+4s\eta_i+O((1+\log d_i)^E)$ above gives $D_i\ge t_i/B-o_e(1)$ after multiplying by $d_i/(p^2m)$. Pass to a subsequence with fixed number of orbits, counting multiplicities, and take limits of the normalized quantities. The preceding bounds ensure compactness. Every limiting $x_i$ is positive by the coarse degree estimate. Nonnegativity of the determinant bracket gives $t_i\ge x_i/2>0$. The pointwise inequalities then give
$$
  t_i/B\ \le\ D_i\ \le\ x_i(2t_i-x_i)
        =t_i^2-(t_i-x_i)^2\ \le\ t_i^2.
$$
Thus **every non-torsion orbit consumes at least $1/B$ of the total height budget** in the limit, independently of $e$. If $B<2$ this alone excludes a split. If $B\ge2$ and there are at least two orbits, set $a=1/B$. Each orbit's share $t_i$ lies in $[a,1-a]$. Isolating any one gives
$$
 \sum_j D_j\le t_i^2+\Big(\sum_{j\ne i}t_j\Big)^2
        \le t_i^2+(1-t_i)^2\le (1-a)^2+a^2 .
$$
This last bound is sharp for the limiting numerical inequalities, as shown by $x_i=t_i\in\{a,1-a\}$ at two indices and $D_i=t_i^2$. In particular it suffices to certify a critical-field lower coefficient *strictly greater than* $1-2/B+2/B^2$ for each fixed auxiliary degree in the reduction. Its required precision is independent of that degree. For $B=2$ it recovers the half-discriminant obstruction in the [bounded-degree proof](../spectrum/fermat-spectrum.tex). For arbitrary $B\ge2$ the same criterion uses only a fixed coarse inequality and one sufficiently accurate lower estimate. The hypotheses on the arithmetic lower estimate are unchanged. The [Lean file](DominantFactor.lean) proves the two finite inequalities `orbit_height_share` and `split_discriminant_budget`.

There is also a finite test once numerical error bounds are available. Suppose $t_i\ge t_0>0$, $\sum_i t_i\le T$, and $a t_i-l_i\le D_i\le t_i^2+v_i$, with $l_i,v_i\ge0$. Set $a'=a-\max_i(l_i+v_i)/t_0$. Then $t_i(a-t_i)\le l_i+v_i$ implies $t_i\ge a'$. If $a'>0$, a split requires $2a'\le T$ and
$$
   \sum_iD_i\le (T-a')^2+(a')^2+\sum_i v_i .
$$
Indeed each $t_i$ then belongs to $[a',T-a']$, and the same argument applies after scaling by $T$. To use this at a particular exponent one must bound the errors and produce a larger lower bound in the same normalization. A formal limiting coefficient alone does not certify that exponent.

The [integral critical quotient](critical-quotient.md) identifies factorwise corrections at the primes dividing $p-1$ and extends the simple-valuation lower divisibility to all primes, including the exponent. Run `gp -fq < check_critical_discriminant.gp` for the checks through 61 against polynomial discriminants and through 43 against field discriminants. For example at $p=11$, the three centers modulo 31 are $a=2,16,30$. Lifting $\zeta$ to a tenth root modulo $31^2$ gives $F(a)/31\equiv4,29,4\pmod{31}$ respectively. These three centers contribute $31^3$ to the product of the factor discriminants. In the pinned environment in `../thirteen/lean`, run `lake env lean ../../mirimanoff/DominantFactor.lean`, `lake env lean ../../mirimanoff/CriticalFactors.lean` and `lake env lean ../../mirimanoff/UnitHeightGap.lean`.
