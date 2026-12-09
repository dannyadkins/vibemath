# Sampling moving rational functions at Fermat critical ratios

Consider an auxiliary curve in the torus given, in coordinates $t=x/y$, by
$$
          y^k P(t)=Q(t),\qquad k\ge1 .
$$
Here $P,Q\in\mathbb Z[T]$ are nonzero, relatively prime over $\mathbb Q$, their combined coefficient vector is primitive, and the torus equation is geometrically irreducible. Fix bounds on $k$ and on the degrees, allow all coefficients to vary, and suppose both $Q/P$ and $t^kQ/P$ are nonconstant. Write $C$ for the projective plane closure in the original $(x,y)$ coordinates, $l$ for its plane degree, and $M$ for the logarithmic Mahler measure of its primitive equation. Denote by $D_{\rm nt}$ the product of the discriminants of the distinct non-torsion orbits as in the [diagonal proof](diagonal-critical-heights.md).

**Manuscript theorem.** Under the supplied relative $abc$ input, uniformly over this family with $M>0$,
$$
                \liminf_{p\to\infty}\frac{\log D_{\rm nt}}{p^2M}\ge1.
$$
For sufficiently large $p$, uniformly, there is a single non-torsion orbit of multiplicity one and its degree is $(1-o(1))lp$. Consequently all smooth rational conics through at least one of the three coordinate vertices exclude non-torsion points of degree at most $p-2$ for sufficiently large $p$. This includes conics whose tangent at the vertex is a coordinate axis and conics with singular reduction at the exponent prime.

For the conic application take the vertex $(0:0:1)$ after permuting the signed Fermat coordinates. Its homogeneous equation has a quadratic part in $X,Y$ and a linear part times $Z$. Dehomogenizing in the ratio gives $k=1$ as above. A common nonzero root of the two parts gives a line component, and common powers of $t$ can be cancelled in the torus. Constancy of either indicated function would make the conic a line in the torus. If $M=0$, the equation in this family is a binomial with coefficient ratio $\pm1$, as shown below. Its non-torsion points have multiplicatively dependent coordinates and degree at least $p$ by the [rank-one theorem](../degree-reductions.tex). The same argument covers curves of the displayed form of any fixed plane degree at least two. A general conic missing the coordinate vertices has three terms in $y$ in this chart and needs an additional argument.

## A height sampling estimate

Put $H=\max(1,\|P\|_\infty,\|Q\|_\infty)$ for coefficient maxima and
$$
 A=PQ'-P'Q,\quad B=kPQ+tA,\quad U=t^{p-1}B+A.
$$
Both $A,B$ are nonzero by hypothesis. Let $T$ consist of the distinct simple roots of $U$ at which $tPQAB\ne0$. Its size is $N=p+O(1)$ with constants depending only on the degree bounds. To check multiplicities first remove $\gcd(A,B)$, of bounded degree. At a nonzero root of the remaining equation the two coefficients are units; its excess multiplicity is bounded by the order of the control
$$
             J=(p-1)BA+t(B'A-BA').
$$
Use the reduced pair for this multiplicity count. The control is nonzero for large $p$ since $t^{p-1}B/A$ is nonconstant. The multiplicity at zero is bounded by the degree of $A$, and removing roots of any fixed-degree controls costs only a bounded total multiplicity by the same argument. The identity for the unreduced pair remains valid at every retained root. Crucially
$$
       S=\sum_{t\in T}h(t)\le m(U)\le\log\|U\|_1=O(\log(2H)).
$$
Indeed $T$ is Galois stable, and all complementary primitive integer factors have nonnegative Mahler measure. The large power in $U$ does not appear in its coefficient bound.

Uniformly as $p\to\infty$ we claim
$$
 \sum_{t\in T}h([P(t):Q(t)])=NM+o\big(N\log(2H)\big).
$$
Two arguments suffice, according as $H$ tends to infinity or stays bounded. This proves uniformity by the subsequence criterion. Clearing a Laurent monomial and changing torus coordinates preserves Mahler measure. Jensen gives $M=\int\log\max(|P(z)|,|Q(z)|)$ on the unit circle with normalized Haar measure. In particular $M=\log H+O(1)$ by the coefficient–Mahler bound and the triangle inequality. If $M=0$, both integer polynomials have measure zero and their absolute values agree on the unit circle: the nonnegative difference between the maximum and either log absolute value has integral zero. Their nonzero roots are roots of unity by the univariate Kronecker theorem. Equality of absolute values on the circle and coprimality then force both to be signed monomials. Consequently $M\gg\log(2H)$ over the positive-measure cases.

### Coefficients tending to infinity

Use the chordal distance $\delta_v$ on the projective line formed with the maximum coordinate norm. At finite places it is ultrametric. At infinity it lies between the usual spherical chordal distance and twice that distance, so $\delta_v(s,t)\le4\max(\delta_v(s,z),\delta_v(t,z))$. Roots and places can be evaluated in a common splitting field; the Galois-stable sums permit one choice of extension of each rational place. Put $E_v=\sum_{i<j}\log^+(1/\delta_v(t_i,t_j))$. By the product formula,
$$
 \sum_v E_v\le (N-1)S+\tbinom N2\log2,\qquad
 \sum_{v\,\mathrm{finite}} E_v\le (N-1)S+\tfrac N2\log N.
$$
For the first bound use $\delta_\infty\le2$. For the second use the Vandermonde determinant at infinity with row $i$ divided by $\max(1,|t_i|)^{N-1}$; its absolute value is at most $N^{N/2}$ by Hadamard.

For a target $z$ and a cutoff $L\ge0$, the sum of the truncated depths $\min(L,\log^+(1/\delta_v(t_i,z)))$ is at most $L+\sqrt{2LE_v}$ at a finite place, and at most $N\log4+L+\sqrt{2LE_v}$ at infinity. To see this, integrate the count $h(s)$ of points within $e^{-s}$ of the target up to depth $L$. For each pair counted at depth $s$ its mutual depth is at least $s$ at a finite place, and at least $s-\log4$ at infinity. Beyond the initial archimedean interval the integral of $\binom{h(s)}2$ is at most $E_v$. Use $h\le1+\sqrt{h(h-1)}$ and Cauchy–Schwarz. This estimate allows identical target and sample points.

Homogenize $P,Q$ to degree $m_0=\max(\deg P,\deg Q)$. They have nonzero homogeneous resultant $R$, since there is no common finite or infinite root. Let $c_v$ be the log of the larger homogeneous Mahler norm of the two forms (Gauss norm at finite places). Then $c_q=0$ by primitivity and $c_\infty=\log H+O(1)$. On points with maximum coordinate norm one, the log of the maximum of the two evaluations lies above $-b_v$ where $b_v\ge0$ and $\sum_v b_v=O(\log(2H))$. Indeed the Sylvester adjugate expresses $R$ times either pure power of degree $2m_0-1$ in the two forms, with integral multipliers of coefficient size $(2H)^{O(1)}$. Take $b_q=v_q(R)\log q$ and $b_\infty=O(\log(2H))$. For arbitrary homogeneous coordinates use the corresponding scale factor.

Choose a dominant form independently at each place. Factoring it into linear forms, including any roots at infinity, bounds the deficit below $c_v$ on normalized coordinates by the sum of the truncated depths at its at most $m_0$ roots, with cutoff $L_v=\max(0,c_v+b_v)$. This follows both from the factorization by chordal distances and from the preceding uniform lower bound. Since $\sum L_v=O(\log(2H))$, the total deficit for the sample is
$$
 O\left(N+\log(2H)+\sqrt{\log(2H)\,[NS+N^2]}\right).
$$
The upper bound is $N\sum c_v+O(N)$ on normalized coordinates by the Gauss norm and the archimedean coefficient estimate. Restoring scales adds $m_0 S$. As $H\to\infty$ these errors are $o(N\log(2H))$. This proves the sampling claim in this range.

### Bounded coefficients

It suffices to fix $P,Q,k$. The finite-place deficit is $O(1+\sqrt{N\log N})$ by the stronger finite energy bound, and the finite-place scale cost is $O(S)$. At infinity the sample arguments equidistribute on the circle. Here this follows directly from Newton's identities. For each fixed $j>0$ the sum of the $j$th powers of all roots of $U$ is bounded independently of $p$: the top $j$ normalized coefficients come from $t^{p-1}B$ and stabilize. All roots have bounded absolute value by the ordinary root bound; removing the bounded number of exceptions with multiplicity changes the sum by $O_j(1)$. Also $\sum_{t\in T}|\log|t||\le2S$ using $h(t^{-1})=h(t)$. Replacing each $t^j$ by $(t/|t|)^j$ therefore costs $O_j(1)$ in total. The normalized Fourier coefficients tend to zero, giving equidistribution by trigonometric approximation. The continuous function $\log\max(|P|,|Q|)$ on a bounded complex disk is uniformly continuous since $P,Q$ have no common root. The vanishing mean radial deviation allows applying equidistribution to its values at the actual roots. Its circle integral is exactly $M$. This proves the other half of the claim.

## Critical values and field discriminants

For each retained root define $S_0=1+t^p$, so that $B S_0=kPQ$. The critical value to use in its actual field $K=\mathbb Q(t)$ is $W=(Q/P)^p S_0^k$. It is the $k$th power of the original Fermat sum on a lift. The bounded-degree formula for $S_0$ gives
$$
 \sum_{t\in T}h(W)=pNM+o(p^2\log(2H)).
$$
Indeed $|h(W)-p h(Q/P)|\le k h(S_0)$, and $h(S_0)\ll\log(2H)+h(t)$. Values $W=1$ contribute zero height. The sum over critical fields of their degree times their log root discriminant is $O(p\log(2pH))$ by the generator bound $\Delta_K\le\log [K:\mathbb Q]+2([K:\mathbb Q]-1)h(t)$. This uses the sum $S$ and does not require a bound on every critical root separately.

The section equation is $F=(1+T^p)^kQ^p-P^p$. In every characteristic $q\ne p$ it has nonzero reduction if $p>k$: if both polynomials survive, the orders at the simple roots of $1+T^p$ in an alleged identity of $p$th powers would be $k$ modulo $p$. If only one survives, nonvanishing is immediate. Primitivity excludes both vanishing identically. At primes where $t,P,Q,A,B,J$ are units, and $q\nmid6kp$, the critical center is a simple finite residue root of $U$, by $tB U'=-J$ there. Hensel lifting it over the unramified extension generated by its residue proves both uniqueness in that disk and recovery of the full residue degree. No leading coefficient is inverted. At a valuation-one zero of $W-1$ the polynomial $F$ has valuation one and $F'$ vanishes in the residue field, since the logarithmic derivative of $W$ is zero there. Weierstrass preparation gives the Eisenstein branch in the [projective local argument](diagonal-critical-heights.md#transfer-to-the-actual-point-fields). The Fermat coordinate $y$ is recovered from $y^k=Q/P$ and $y^p=1/S_0$ by Bézout since $p>k$. Distinct residue disks therefore contribute to the discriminants of actual point fields. Torsion fields are unramified at the counted primes.

Finally the discarded support at each critical point, including the nonunits of $W$, has normalized weight $O(\log(2pH)+h(t))$: each of the indicated controls has bounded degree and coefficient size $(2pH)^{O(1)}$, and $W$ is a product of powers of $Q/P$ and $S_0$. Applying the same simple-prime count from the relative height inequality and taking slopes down to one proves the lower discriminant bound. The [plane determinant upper bound](../asymptotic/fermat-asymptotic.tex) and coarse linear lower bound for non-torsion degrees now give the claimed unique orbit. The Cartier-divisor verification of its spanning cutoff also applies here since all torus points of this model are smooth.

[Lean critical-scale and multiplicity identities](RadialCriticalSection.lean) · [Exact polynomial and field checks](check_radial_sections.gp)
