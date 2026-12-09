# An interpolation determinant for the whole Fermat curve

The following manuscript proof replaces the analytic critical-height estimate in the [conditional large-prime theorem](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve). It applies to moving auxiliary equations of **every fixed degree**, including singular curves and rationally irreducible curves with conjugate geometric components. It uses the actual residue fields of the Fermat points. The resulting eventual formula still leaves a finite set of exponents undetermined.

## An inequality for a Galois-stable set of points

Let $f(T,Y)\in\mathbb Z[T,Y]$ be primitive and irreducible over $\mathbb Q$, with bidegree $(s,r)$ and $r\ge1$. Let $Z$ be a finite Galois-stable set of $N$ distinct affine geometric points on $f=0$. Write $M=m(f)$, $S_T=\sum_Z h(t)$ and $S_Y=\sum_Z h(y)$ for the *geometric* sums of absolute logarithmic heights. As $N$ grows with $r,s$ bounded,
$$
 S_Y\ \ge\ \frac Nr M-O_{r,s}\big(\sqrt N[ M+S_T+\log(2N)]\big).                 \tag{1}
$$
In particular the estimate can be used when projection to the $T$-line has degree greater than one. It does not require separation by that projection.

Put $J=\lfloor\sqrt N\rfloor$ and $I=\lfloor(N-1-sJ)/r\rfloor$, taking $N$ large enough that $I\ge s$, $J\ge r$. On the curve in $\mathbb P^1\times\mathbb P^1$ a rational form of bidegree at most $(I,J)$ either contains the whole curve or meets it in at most $rI+sJ<N$ distinct geometric points by Bézout. Indeed a rational form containing one geometric component must contain all its conjugates, and $f$ is irreducible over $\mathbb Q$. Thus every rational relation on the columns $t^i y^j$ for $0\le i\le I$, $0\le j\le J$ comes from a multiple of $f$. Gauss's lemma gives an integral kernel basis consisting of the coefficient vectors of all shifts $T^iY^j f$ in the box. Put $L=(I-s+1)(J-r+1)$, $b=(I+1)(J+1)$ and $m=b-L$.

The full evaluation matrix over a splitting field has exactly that kernel after scalar extension. To see this, first evaluate over $\mathbb Q$ into the product of residue fields, one per rational orbit. Tensor the evaluation map with the splitting field; the product algebra splits into one factor for each geometric sample. Now choose any $m$ independent geometric rows. Their kernel is the same as that of the full matrix. The selected rows need not be Galois-stable. This works when $m<N$ and requires no assumption on smoothness or surjectivity of evaluation.

The Euclidean covolume of this primitive kernel is at least $\exp(LM)$. Orthogonalize the basis in increasing lexicographic monomial order. Each residual is the coefficient vector of $fQ$ for a real polynomial $Q$ of leading coefficient one. Iterated Jensen gives $m(Q)\ge0$ and Parseval gives $\|fQ\|_2\ge\exp(m(fQ))$. Multiply the resulting bounds.

For the opposite bound, form the matrix of the $m$ selected rows over the splitting field. Its maximal minors are proportional, up to complementary signs, to the complementary minors of the integer kernel basis. Those integer minors have gcd one by primitivity. Their Euclidean norm is the kernel covolume by Cauchy–Binet. At finite places the maximum norm of the evaluation minors is at most the product of the row maxima. At infinity their Euclidean norm is at most $b^{m/2}$ times that product by Hadamard on the row Gram matrix. The common proportionality scalar cancels by the product formula. Thus
$$
             LM\le I S_T+J S_Y+\tfrac N2\log b.
$$
All absolute values are summed with the usual normalized local degrees. Each row maximum is bounded by $\max(1,|t|)^{I}\max(1,|y|)^J$. Sum over the selected rows and then use nonnegativity of the heights to enlarge both sums to all samples, and $m\le N$. Now $L/J\ge N/r-O_{r,s}(J+N/J)$, $I/J=O_{r,s}(\sqrt N)$ and $b=O_{r,s}(N^{3/2})$, proving (1).

## Heights above a coordinate of small height

The same rectangle gives a consequence independent of the Fermat equation or any relative $abc$ inequality. For a single closed point $(t,y)$ of degree $N$ on a primitive irreducible $f$ as above,
$$
 h(y)\ \ge\ \frac{M}{r}-O_{r,s}\!\left((1+M)
          \sqrt{h(t)+\frac{\log(2N)}{N}}\right).                         \tag{3}
$$
The constant is independent of the coefficients of $f$. To see this, let $z=h(t)+\log(2N)/N$. For $z$ sufficiently small in terms of the bidegrees, choose $J=\lceil N\sqrt z\rceil$ and use the same rule for $I$ as above. We have $rI+sJ<N$, $I=O_{r,s}(N)$ and $b=O_{r,s}(N^2)$. After dividing the determinant bound by $NJ$, the loss from $L$ is $O_{r,s}(M[J/N+1/J])$, the contribution of the first coordinate is $O_{r,s}(Nh(t)/J)$, and the Gram determinant costs $O_{r,s}(\log(2N)/J)$. These give (3). If $z$ is bounded below, nonnegativity of height proves the inequality after increasing the constant.

The [two-sided estimate for lifts](heights-of-lifts.md) gives a matching upper limit uniformly for moving equations, using a confluent Vandermonde determinant and a resultant. In particular for fixed $f$ and distinct algebraic $t_i$ with $h(t_i)\to0$, every choice of roots $f(t_i,y_i)=0$ satisfies $h(y_i)\to M/r$.

## Application to all critical ratios

Let $C$ be a rationally irreducible plane auxiliary equation of bounded degree $e$. Exclude components on which $x$, $y$ or $t=x/y$ is constant. In the torus substitute $x=ty$ and remove any common monomial from the resulting polynomial to obtain $f(t,y)$. This preserves logarithmic Mahler measure and coefficient maximum $H$; the bidegrees are bounded in terms of $e$. Define
$$
       A=f_t,\qquad B=yf_y-t f_t,\qquad n=p-1.
$$
On every component $f_y,A,B$ are generically nonzero: $t$ is a nonconstant separating parameter, $dy/dt=-f_t/f_y$, and $dx/dt=B/f_y$. A critical point of $y^p(1+t^p)$ in this chart satisfies $t^n B=A$. At such a point
$$
               W=y^p(1+t^p)=y^p\,y f_y/B .
$$

On the geometric normalizations let $Z$ consist of the simple zeros of $t^n B/A-1$ at smooth torus points with $t,y,A,B,f_y$ finite and nonzero. Then $N=rn+O_e(1)$. Indeed the map $t$ has total degree $r$ on these components. Multiplying $t^n$ by the fixed-degree rational function $B/A$ changes its degree by at most the degree of the latter, which is bounded by Bézout. Excess multiplicity in the fiber of one is bounded by zeros of the meromorphic differential $n\,dt/t+dB/B-dA/A$. It is nonzero once $n$ exceeds the bounded degrees, and has at most a bounded number of poles, each simple. Its zero divisor has bounded degree by the genus bound. Removing the bounded number of singular branches, exceptional charts and zeros or poles of the named controls therefore costs only $O_e(1)$ roots with multiplicity.

The polynomial $V(T,Z_0)=\mathrm{Res}_Y(f,A-Z_0B)$ is nonzero. It has bounded bidegree and integer coefficient sum $(2H)^{O_e(1)}$ by its fixed-size Sylvester determinant. For $n>\deg_T V$, substituting $Z_0=T^n$ does not cancel terms with different $Z_0$-degrees. Every $t$ in the critical set is a root, and at most $r$ selected points share any $t$. The univariate height formula and Gauss's lemma now give
$$
                 S_T\le r\,m(V(T,T^n))\ll_e\log(2H).
$$
Apply (1). Further, $f(t,Y)$ is nonzero at any finite $t$ (a common zero of its coefficient polynomials would give a vertical component). The root-height inequality gives $h(y)\ll_e\log(2H)+h(t)$; one proof uses the local Mahler bound on a polynomial over $\mathbb Q(t)$, with its coefficient heights bounded by evaluation. Polynomial evaluation then bounds $h(yf_y/B)$ by the same quantity. It follows that
$$
  \sum_Z h(W)\ \ge\ pn M-O_e\!\big(p^{3/2}[\log(2pH)+M]\big).                     \tag{2}
$$
The loss is lower order than $p^2M$ uniformly whenever $M>0$: for fixed degree $\log(2H)\ll_e M$ by the coefficient–Mahler bound and finiteness at bounded coefficient size. The argument gives a lower bound, which is the direction required for the discriminant comparison.

## Local counting without a leading-coefficient exclusion

For an orbit write $K=\mathbb Q(t,y)$ and $K_0=\mathbb Q(t)$. We have $[K:K_0]\le r$ and $[K_0:\mathbb Q]=O_e(p)$ by the resultant. Applying the relative generator–discriminant bound successively to $t$ and $y$, and summing over geometric samples, gives
$$
 \sum_{\rm orbits}\log|\mathrm{Disc}(K)|\ll_e p\log(2pH).
$$
In detail, the log root discriminant is at most $O_e(\log(2p)+p h(t)+h(y))$ by the discriminant tower formula. Use the bounds on $S_T$ and $h(y)$ above. [Silverman's relative inequality](https://doi.org/10.1215/S0012-7094-84-05118-4)

Put $\partial=f_y\partial_t-f_t\partial_y$ and $U=t^nB-A$. At each selected root the Jacobian minor is controlled by a fixed-degree polynomial:
$$
 tB\,\partial U=J,\qquad J=nAB f_y+tA\partial B-tB\partial A .
$$
Its coefficients have size $(2pH)^{O_e(1)}$, and $J\ne0$ at the root by simplicity. Discard places above $6p$ and those where any of $t,y,A,B,f_y,J$ is a nonunit. The normalized sum of these discarded supports in each $K$ is $O_e(\log(2pH)+h(t)+h(y))$, by bounding the nonunit support of a nonzero algebraic number by twice its height. The same estimate applies to the nonunit support of $W$ by its displayed power factorization.

At each remaining place above $q$, the equations $f=U=0$ and the unit Jacobian have a unique lift of their residue pair in its unramified residue extension, by multivariable Hensel. Since $t,y$ generate $K$, the completion of $K$ here is exactly this unramified field. Distinct good geometric samples reducing to the same residue pair must agree. Now suppose $W-1$ has valuation one and write $h$ for the residue degree of the pair. Over this unramified field, use $t-t_0$ as formal local coordinate on $f$ at the lifted critical point. This is an integral chart since $f_y$ is a unit. The Fermat equation $y^p(1+t^p)-1$ in the chart has constant term of valuation one and zero linear coefficient by criticality. Its reduction has finite vanishing order $j\ge2$. In fact outside $p$ the Fermat plane curve is smooth and geometrically irreducible, so the nonzero primitive auxiliary reduction of degree $e<p$ cannot contain it. The torus change of coordinates preserves this properness of intersection.

Weierstrass preparation therefore gives a unit times an Eisenstein polynomial of degree $j$. Every root of this local factor gives a Fermat point. Its local field contains the unramified field of the residue pair: Hensel-lift the critical system with that residue pair inside the local point field. Conversely the integral chart expresses both coordinates over the degree-$j$ extension. Thus the cluster gives one local prime of residue degree $h$, ramification index $j$ and different exponent at least $j-1$. Distinct Frobenius orbits of residue pairs give distinct primes in the product of point fields. Only non-torsion point fields contribute at these primes since all torsion and cusp fields are unramified away from $6p$. In particular the sum of the full log norms of the retained valuation-one primes of the critical fields is at most the sum of the log discriminants of distinct non-torsion section orbits. This argument permits singular auxiliary reduction away from the selected points and makes no assumption about the leading coefficient of a univariate elimination.

For $W\ne1$ use the supplied height inequality at a fixed available slope $A_0<2$, with its accompanying $B_0,C_0,E_0$. The elementary simple-prime count from the [finite discriminant estimate](contact-discriminant.md#fractional-critical-coordinates-and-values) and (2) give
$$
 \log D_{\rm nt}\ge(2/A_0-1) pnM
 -O_{e,A_0,B_0,C_0,E_0}\!\left(
 p^{3/2}[M+\log(2pH)]+p(1+\log p)^{E_0}\right).
$$
Here $W\ne0$ on the selected chart and $W=1$ contributes zero height. Let $p\to\infty$ at fixed slope and then take the supplied slopes down to one. This proves the uniform lower coefficient one for every fixed auxiliary degree with the chart hypotheses.

## Consequence and remaining scope

In the [whole-curve reduction](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve), a hypothetical sequence of non-torsion points of degree at most $p-2$ has minimal auxiliary degree bounded independently of $p$, degree at least $\kappa p$, and positive auxiliary Mahler measure. Those reductions use the supplied height input and the multiplicative-independence height lower bound. The coordinate-vertex line components are disposed of there by the prime-exponent binomial argument. For every remaining fixed degree $e$, the plane determinant upper estimate is $1-(1-d_*/(ep))^2+o(1)$ on the same normalized discriminant sum, with $d_*$ the largest non-torsion orbit degree. The preceding lower estimate forces $d_*/(ep)\to1$. The remaining $o(p)$ degrees cannot contain another non-torsion orbit or another copy of the largest orbit. For $e\ge2$ that orbit is too large. For $e=1$ the line calculation leaves only $X+Y=Z$. The [conditional Lean theorem on this line](../mirimanoff/ResidualFactor.lean) gives $D(p)=p-5$ for $p\equiv5\pmod6$ and $D(p)=p-7$ for $p\equiv1\pmod6$ **for all sufficiently large primes**. This determinant proof neither identifies the exceptional range nor supplies an all-prime conclusion. Its global algebraic geometry and number-field argument are manuscript mathematics.


## Formal identities and finite checks

The [Lean file](CriticalInterpolation.lean) addresses the separated coefficient blocks in $V(T,T^n)$ and the explicit rectangular degree loss. The [PARI certificate](check_critical_interpolation.gp) tests an auxiliary conic with six nonzero coefficients. At $p=29$ it has 58 critical points. The initial box $(21,7)$ has 120 independent relations and evaluation rank 56; the box $(23,7)$ has full rank 58. The ranks are witnessed modulo 1009, and the conic relations give the matching characteristic-zero upper bound for the first box. The proof only needs 56 independent rows in the first box. The critical elimination has coefficient sum 1960 at $p=29,31,101,1009$.

The certificate also takes 25 rational samples on the cuspidal cubic $(y-t)^2=t^3$, including the cusp. The $6$ by $5$ monomial box has nine integral relations. Selecting 21 independent rows, it verifies the complementary Gram determinant identity exactly over $\mathbb Q$, using a kernel minor of determinant one.

A different smooth conic, $x^2+xy+y^2-75(x+y)+1827=0$, has two critical points with the **same** ratio $t=1$, namely $(21,21)$ and $(29,29)$. Each critical value minus one has valuation one at 3191, and the two Jacobian minors are units. The section has one orbit with residue field of degree 58; PARI verifies that 3191 has discriminant valuation exactly two. This example requires keeping both residue pairs. From the pinned environment run `lake env lean ../../conic-exclusion/CriticalInterpolation.lean` and `gp -fq -s 120M ../../conic-exclusion/check_critical_interpolation.gp`.
