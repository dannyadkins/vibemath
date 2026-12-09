# Heights forced by simultaneous specialization to the standard Fermat points

Let $H$ be the maximum coefficient magnitude of the primitive minimal polynomial of **any one** of the signed ratios $-X/Y$ of a non-torsion closed torus point of degree $d<p-1$. The same bound below holds for each ordered pair of coordinates.

**Computer-assisted proof draft.** At exponent 29 the following lower bounds hold without assuming a class number for $\mathbb Q(2^{1/29})$, any analytic rank conjecture, or the supplied height inequalities.

| Degree | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $H$ is at least | $10^{45}$ | $10^{156}$ | $10^{11}$ | $10^{83}$ | $10^{10}$ | $10^{80}$ | $10^8$ | $10^{76}$ |

At exponent **65537**, a quadratic non-torsion point would require **$H\ge10^{255885}$** for each ratio. A degree-30 auxiliary form has order 270 at each of the two cube-root points and gives this bound. The computations constrain possible global points. They give no finite upper bound without a further input. The [degree-by-degree explicit upper box](README.md) uses the supplied hyperbolic height assertion.

## Common residue divisors

Use $S=X+Y+Z$, $Q=XY+YZ+ZX$, $R=XYZ$. Let $p$ be regular, $p=3m+2$, and suppose the entire divisor of conjugates at $p$ is supported on the three standard cusps and the two standard cube-root points $W_+,W_-$. The latter have equal multiplicity by [regular-prime symmetry](../cyclotomic-reduction/exponent-orbits.md). This hypothesis holds for $p=29$, $d<24$ by the single nonstandard orbit of size 24, and for $d=2$ at every regular $p\ge11$: on the residual line every noncuspidal orbit has size at least three except the cube-root pair.

Take all primes $q=kp+1$ with $(k+1)d<p-1$, and write $M'$ for their product, $M=pM'$. The [two-prime specialization theorem](../twentynine/ordered-specialization.md#an-unconditional-two-prime-range-at-regular-exponents) gives the same ordered reduction, with multiplicities, at every one. For $p=29$ in degree two these primes are $59,233,349$. In degree three they are $59,233$, and in degrees four through nine just $59$. For $p=65537$, $d=2$, there are 1,616. The [verifier](ratio_height.py) checks primality and Kummer regularity by computing the coefficients $B_i/i!$ of the inverse series of $(\exp T-1)/T$ through $p-3$ in $\mathbb F_p$.

## Comparing divisibility to coefficient height

Use the representative $(-t,1,z)$, $z^p=t^p-1$, and write $a>0$ for the leading coefficient of the primitive minimal polynomial of $t$. By the field-recovery argument in the [equations note](README.md#searching-with-two-univariate-polynomials), $t$ generates the degree-$d$ point field $K$. For an integral homogeneous form $B$ of degree $e$ put
$$
                   N_B=a^e\operatorname{Norm}_{K/\mathbb Q}(B(-t,1,z)).
$$
At every finite place the maximum norm of the three coordinates is $\max(1,|t|)$. At every rational prime, the valuation of $a$ accounts exactly for the poles of its conjugates by multiplicativity of the Gauss norm. Thus $N_B$ is an integer and its valuation is the sum of the valuations of the evaluations on locally normalized triples. At archimedean places the maximum is at most $2^{1/p}\max(1,|t|)$. The Mahler measure of the primitive ratio polynomial is at most its Euclidean coefficient norm, so
$$
             |N_B|\le\|B\|_1^d\,2^{ed/p}(\sqrt{d+1}\,H)^e.                 \tag{1}
$$
The triple may be permuted when choosing $B$ while retaining the original $H$.

If any cusp occurs, choose $B$ to be the sum of the two coordinates nonzero at that cusp. It does not vanish on a global torus point. Write $c$ for the multiplicity there. With normalized valuation $v_q(q)=1$, at the selected good-prime cusp $v_q(B)=p\,v_q(z')$ for the remaining coordinate $z'$ in a unit affine chart. This follows by expanding around the ratio $-1$, since $q\ne p$. At $p$ the corresponding value is $p\,v_p(z')-1$: the ratio differs from $-1$ by valuation at least $1/e_v>1/(p-1)$ for local ramification index $e_v\le d$. In each full local orbit the sum of the positive valuations of $z'$ is a positive integer. Other normalized evaluations have nonnegative valuation. Consequently
$$
                        p^{p-c}(M')^p\mid N_B .
$$
This applies to every odd $d$ covered by the specialization hypothesis, because the cube-root pair consumes even degree. The table uses $c\le d$.

## A conic with fifth-order contact

Suppose all reductions are $W_\pm$. In normalized triples, $S,Q$ reduce to zero and $R$ is a unit. Put $A=(m+1)/2=(p+1)/6$. The symmetric power sum $X^p+Y^p+Z^p$ divided by $p$ has terms
$$
   R^m(AS^2-Q)+\sum_{j=1}^m R^{m-j}
      \sum_{a+2b=3j+2} (-1)^b
      \frac{(a+b+m-j-1)!}{a!\,b!\,(m-j)!} S^a Q^b .                      \tag{2}
$$
This follows from $-\log(1-ST+QT^2-RT^3)$. All coefficients are integral except that of $S^p$, which is $1/p$, by the Frobenius identity modulo $p$ before division. At $S=0$ the unit coefficient of $Q$ and the higher powers of $Q$ show that a point reducing to $W_\pm$ has $Q=0$, and hence is one of those exact points. We may use $S\ne0$.

At all chosen primes one has $v(Q)\ge2v(S)$. Otherwise the $Q$ term of (2) has uniquely smallest valuation, since every subsequent monomial has weight at least five for weights $(1,2)$ on $(S,Q)$. At $p$ the exceptional term has valuation $p v(S)-1>2v(S)$ since the local ramification index is at most $d/2$. Indeed the embeddings above either of the two geometric residue points have multiplicity $d/2$, bounding the ramification index there even after unramified base change. It follows that $B=Q-AS^2$ has valuation at least $5/e_v$ at all these places, including $p$ where $p-e_v\ge5$. The total contribution at each rational prime is at least 10. If the two residue points are rational there are at least two separate local orbits. Otherwise their residue degree is at least two. In either case the sum of $1/e_v$ over all geometric embeddings is at least two.

For $M'>1$, the conic cannot contain this global point. Normalize $S=1$, $Q=A$. The three coordinates satisfy $x^3-x^2+Ax=R$. Substitution in (2), now before dividing by $p$, gives each coordinate an integral polynomial of degree $p-5$ with leading coefficient
$$
                L=p\,m(m+1)(3m+1)(2m+1)/120 .
$$
The degree follows from cancellation of $R^m$ and the displayed coefficient from the three terms at $R^{m-1}$. Every prime divisor of $L$ is at most $p$. Thus the three coordinates in the $S=1$ chart are integral at every $q>p$. They could not all specialize in $S=0$ there. We conclude $M^{10}\mid N_B\ne0$, and (1) applies with $\|B\|_1=9A-3$.

The [conic calculator](osculating_conic.py) also determines this intersection in characteristic zero for $p=11,17,23,29,41,89$. The primitive part is irreducible by intersecting modular factor-degree subset sums at primes preserving its degree. For $p=29$ the lists at $2,23,79$ are $(3,5,6,10),(2,4,18),(3,7,14)$, which have no shared subset sum from one through twelve. The verifier multiplies the factors back and independently checks their irreducibility in a second FLINT representation. Thus one coordinate $x$ has degree $p-5$. The other two satisfy a quadratic with discriminant $1+2x-3x^2-4A$. A simple linear root at a prime where this discriminant is nonsquare proves that the ordered point field has degree $2(p-5)$. For $p=29$ one can take $x=6\bmod11$. In each case this single orbit exhausts the section off $S=0$, since every root produces two ordered triples. It is non-torsion: two coordinates of equal complex modulus relative to the third can solve the Fermat equation as roots of unity only in the standard pair or its $p$th-root twists. For the twisted torus points the ratio field contains $\mathbb Q(\zeta_{3p})$ of degree $2(p-1)$, as is also seen by taking their $p$th powers and removing their sixth-root parts. A coordinate cusp off $S=0$ would have one normalized coordinate zero, contrary to the irreducible coordinate polynomial of degree greater than one. The conic contact in characteristic zero was derived in the [degree-spectrum argument](../spectrum/fermat-spectrum.tex).

## An infinite family approaching a double line at 29

Write $F=F_{29}$. For every positive integer $b\equiv29\pmod{3135}$ the conic
$$
                             S^2+bQ=0
$$
meets $F$ outside $S=0$ in **one closed point of degree 54**. These conics have arbitrarily bad reduction at 29. For instance $b=29^{1+90j}$ works for all $j\ge0$. In fact every exact positive valuation $v_{29}(b)=k$ occurs in this congruence class by the Chinese remainder theorem. The conic is smooth over $\mathbb Q$ because its symmetric matrix has eigenvalues $3+b,-b/2,-b/2$. For $29^k\mid b$ its equation reduces to $S^2=0$ modulo $29^k$.

On $S\ne0$ multiply each coordinate by $b/S$. The new coordinates have sum $b$ and pair sum $-b$. If one of them is $x$, their product is $r=x^3-bx^2-bx$. Their power sums satisfy $u_n=b u_{n-1}+b u_{n-2}+r u_{n-3}$, starting at $3,b,b^2+2b$. The coordinate polynomial $u_{29}$ has degree at most 27 in $x$: in symmetric coordinates a term of weight 29 contains at most nine copies of $r$. Modulo 3, 5 and 11 the factorizations have degree lists $(5,10,12)$, $(3,4,8,12)$ and $(2,4,7,14)$ respectively. All preserve degree 27 and there is no common subset sum between one and thirteen. This proves irreducibility for every such $b$. The other two coordinates have quadratic discriminant $b^2+4b+2bx-3x^2$. At the simple root $x=17\bmod19$ this is a nonsquare. Hensel lifting embeds the coordinate field in $\mathbb Q_{19}$, so adjoining the second coordinate doubles the degree. Conversely each root and each ordering of the other two coordinates gives a point. The only points in $S=0$ satisfy $Q=0$ and are $W_\pm$. Each has multiplicity two by the conic expansion above ($1+5b\ne0$), exhausting the total Bézout degree 58. The orbit of size 54 contains neither cusps nor torus torsion points by the same degree test as above.

The [finite certificate](degenerating_conic.py) verifies the four reductions and computes the common period 90 using the multiplicative orders of 29 modulo the certificate primes. This tests uniformity with unbounded coefficients at one exponent, where the conics can be chosen to approach a nonreduced curve with any prescribed precision.

## Higher contact by rational linear algebra

Work at $W_\pm$ with $u=S^3/R$ and $v=Q/S^2$. Divide (2) by $R^m S^2$ to get
$$
                         v=A+\sum_{j=1}^m t_j(v)u^j .                     \tag{3}
$$
The coefficients of $t_j$ are exactly those of the inner sum of (2) with the factors $S^aQ^b$ replaced by $v^b$. There is a unique formal solution with constant $A$, by coefficient recursion. At $q>p$ it has integral coefficients and converges to the required solution whenever $v_q(u)>0$. Uniqueness follows since the right side is a strict contraction on integral values.

Take an auxiliary degree $E<p$ divisible by three. Use monomials $S^a(Q-AS^2)^bR^c$ of weight $a+2b+3c=E$. After division by $R^{E/3}$ their series are $u^{E/3-c}(v-A)^b$. The [contact verifier](contact_height.py) finds an integral primitive linear combination killing the first $n-1$ coefficients, where $n$ is the number of monomials. It computes and checks the first nonzero coefficient at order $k$, so the form has contact at least $3k$ in the local parameter. It bounds the coefficient sum norm by $\sum |b_{abc}|3^a(9A-3)^b$. The implementation uses $u=w$ or $u=pw$ to keep the jet integral; these choices preserve its order and leading-unit tests at $q>p$. Substituting the entire truncated solution back into (3) checks all coefficients used. A second check works modulo 1009: set $S=T$, $R=1$, substitute the computed $Q$-series and take the trace of the $p$th power of a root of $z^3-Sz^2+Qz-1$ by binary powering.

If the leading coefficient is a unit at **one** selected good prime, $B(P)\ne0$: there $u\ne0$ and the leading term dominates all higher terms. At **every** selected good prime the order gives $v_q(N_B)\ge6k$. At $p$ pass locally to an element $\rho$ satisfying $\rho^m=p$. Substitution $u=\rho w$ makes all coefficients of (3) integral, even the pure term with denominator $p$. Every point in the disk has $v_p(w)=3v_p(S)-1/m>0$. The order-$k$ cancellation remains valid after this change. Its contribution to the rational integer $N_B$ is at least $\lceil6k-dk/m\rceil$ by the same two-orbit count used for the conic. Combining these divisibilities with (1) gives the table, using Arb intervals for the final logarithms. At $65537$ the degree-30 form uses $k=90$; its coefficient sum norm is bounded by an integer of 97,883 bits.

There is a uniform consequence for fixed $d$. Along **any sequence** of regular primes $p=5\bmod6$ with standard reduction as above and $\log M'/\log p\to\infty$, the required coefficient height grows faster than every fixed power of $M'$. For $d=2$ the standard-reduction condition is automatic. This implication makes no assertion about the distribution or infinitude of regular primes in such a sequence.

Here is the uniformity argument. Fix $E$ and treat $m$ as an indeterminate over $\mathbb Q$. For each fixed $j$ the coefficient of $v^b$ in $t_j$ is a polynomial in $m$: its factorial ratio is the product of $a+b-1$ successive integers starting at $m-j+1$, divided by $a!b!$. For a positive integral $m$ all $j>m$ terms vanish, since this product includes zero. Thus the infinite formal recursion specializes to (3), at every index. Its fixed Taylor coefficients lie in $\mathbb Q[m]$. Choose a nonzero kernel vector over $\mathbb Q(m)$ for the first $n-1$ coefficients and clear denominators to obtain coefficients in $\mathbb Z[m]$. The series of this form is nonzero: an identically zero series would specialize for arbitrarily large primes $p=5\bmod6$ to a nonzero plane form of fixed degree vanishing on a branch of the irreducible degree-$p$ Fermat curve. The form stays nonzero for large $m$ by algebraic independence of $S,Q,R$, and $u$ is a nonconstant function near $W_\pm$. Hence its first nonzero order $k\ge n-1$ and its leading polynomial in $m$ are fixed. The form norm and the absolute numerator of its leading coefficient at large $p$ are $\le p^{O_E(1)}$. If $M'$ grows as stated, at least one selected prime avoids this numerator and the fixed denominators. The good-prime norm estimate alone gives
$$
             \log H\ \ge\ (6k/E)\log M'-O_{E,d}(\log p).
$$
Since $n=\#\{a+2b+3c=E\}$ grows quadratically with $E$, the multiplier $6k/E$ can exceed any fixed constant. The cusp estimate already has multiplier $p$.

## The small coefficient box through degree 23 at exponent 29

At $p=29$ the projection polynomial of any candidate of degree $d<24$ reduces projectively at all these primes to the same $T^{c_X}(T-1)^{c_Z}(T^2-T+1)^b$, with $c_Y$ roots at infinity. Here $M=29$ if no auxiliary prime qualifies. If $H<M$, neither $c_X$ nor $c_Y$ can be positive, as $M$ would divide the nonzero constant or leading coefficient. The missing cusp would give $p^{p-d}(M')^p\mid h(1)\ne0$ and $(d+1)H$ is smaller than this divisor. Thus only the quadratic pair can occur. Odd degrees consequently require $H\ge M$. For even degrees with $H\le(M-1)/2$, the coefficients are the unique centered lifts of a scalar multiple of $(T^2-T+1)^{d/2}$. In degree two this gives only the standard polynomial after primitivization. In all other even degrees through 22 the [exact calculation](ratio_height.py) eliminates every primitive candidate by the necessary integer norm test $|\operatorname{Res}(h,T^{29}-1)|\in\mathbb Z^{29}$ or by reducibility. Thus in degrees 10 through 23 every ratio has $H\ge15$ in even degree and $H\ge29$ in odd degree. The stronger bounds above apply in the smaller degrees.
