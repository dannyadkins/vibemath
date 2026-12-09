# Translates and tangencies on auxiliary curves of bounded degree

Work in the torus of $x^p+y^p=1$. Let $F\in\mathbb Z[X,Y]$ be primitive, irreducible over $\mathbb Q$, of total degree $e\ge1$. Exclude the coordinate axes. Its Newton support is the set of exponent pairs of its nonzero monomials.

**Unconditional consequences (proof draft).** If $p\ge7$ and $p>e^2$, a two-dimensional Newton polygon excludes every multiplicatively dependent non-torsion Fermat point and every torus torsion point except the standard sixth roots. For each fixed $e\ge2$ and all sufficiently large prime $p$, there are at most $e^2$ distinct geometric smooth torus tangencies to $F$ in total. For $e=1$ the exceptional standard line can have two standard contacts. Every repeated non-torsion torus intersection, including one at a singular point of $F$, has residue degree at most $e^2$. The latter assertion allows the coefficients to vary without any height restriction. It covers the previously unresolved possibility of a repeated factor of degree greater than four on a general moving conic at sufficiently large exponents. For collinear support a separate all-prime argument below excludes even simple factors throughout $e<d<p-1$. The unrestricted minimum still requires treating simple factors with two-dimensional support.

## A complete orbit under a torsion translation

Let $\zeta$ be a primitive $p$th root and $(a,b)\ne(0,0)$ modulo $p$. Suppose *all* the points $(\zeta^{ka}x,\zeta^{kb}y)$, $0\le k<p$, lie on a degree-$e$ plane curve with $xy\ne0$. If $p>e^2$ then the curve contains a translate of a one-dimensional subtorus through $(x,y)$. This geometric statement allows reducible curves and arbitrary characteristic-zero coefficients.

Group the terms of the polynomial by $ai+bj\bmod p$. The $p$ equalities say that the polynomial of degree less than $p$ whose coefficients are these grouped evaluations vanishes at all $p$ roots of unity. Hence each group evaluates to zero. Each nonempty group contains at least two monomials. Any two differences within groups, even different groups, have determinant divisible by $p$. Differences lie in the hexagon with vertices $(e,0),(e,-e),(0,-e),(-e,0),(-e,e),(0,e)$. The absolute determinant of two elements of this hexagon is at most $e^2$, by maximizing a bilinear function at pairs of vertices. Hence all within-group differences lie on a single integral direction $(r,s)$, taken primitive. Each group is a Laurent monomial times a univariate polynomial in $X^rY^s$, and each such polynomial vanishes at $x^r y^s$. Their sum vanishes on the entire translate $X^rY^s=x^r y^s$. The same proof works whenever none of the nonzero determinants from support differences is divisible by $p$.

For an example close to the degree threshold, $X^6Y+XY^5-2$ vanishes on the entire orbit $(\zeta^k,\zeta^{-6k})$ at $p=29$. The determinant of $(6,1),(1,5)$ is 29. There is no torus-translate component: along any such component all three terms would have to have the same exponent in its parameter, since a group containing only one term cannot vanish. The two independent differences prevent this.

For a rationally irreducible $F$, if one geometric component is such a translate, each conjugate is given by the same character $X^rY^s$ at a conjugate value. Thus the Newton support of $F$ is collinear. In particular for a two-dimensional support and $p>e^2$ no such full orbit is possible.

For a non-torsion Fermat point with multiplicatively dependent coordinates the [rank-one field argument](../degree-reductions.tex) gives $x=\xi z^a$, $y=\eta z^b$ with $\gcd(a,b)=1$, and $[K:k(z^p)]=p$ for $K=\mathbb Q(x,y)$ and $k=\mathbb Q(\mu(K))$. All $p$ choices of $z$ over $k(z^p)$ are therefore conjugate and supply precisely a full translation orbit as above. More generally, on a rationally irreducible curve with two-dimensional support and $p>e^2$, **any** torus point satisfies
$$
     \mathbb Q(x,y)\subseteq \mathbb Q(x^p,y^p,\mu_p).
$$
Indeed over $\mathbb Q(x^p,y^p,\mu_p)$ adjoining $x,y$ gives a Galois group of translations inside $\mathbb F_p^2$. Any nonzero translation generates a prohibited full orbit. This last inclusion requires no Fermat equation.

There is also an almost complete orbit at any nonstandard torus torsion point. For torsion $x,y$, the equalities $|x^p|=|y^p|=1$ and $x^p+y^p=1$ give the two conjugate primitive sixth roots as $x^p,y^p$. Write $x=x_0\zeta^a$, $y=y_0\zeta^b$, with $x_0,y_0\in\mu_6$ and $(a,b)\ne(0,0)$ for a nonstandard point. The field $\mathbb Q(\mu_6)$ is disjoint from $\mathbb Q(\zeta)$, so the curve contains the $p-1$ points $(x_0\zeta^{ka},y_0\zeta^{kb})$ with $k\ne0$. The polynomial of grouped evaluations at $(x_0,y_0)$ has degree at most $p-1$ and vanishes at all nontrivial $p$th roots. It is a constant multiple of $1+T+\cdots+T^{p-1}$. Since $N=\binom{e+2}{2}<p$ for $p\ge7$ and $p>e^2$, at least one coefficient is zero. (For $e=1,2,3$ check directly, and for $e\ge4$ use $N\le e^2$.) Hence all coefficients vanish. The full translation orbit is on the curve, again ruling out two-dimensional Newton support.

## A degree gap for every curve with collinear support

For every odd prime $p$, take a rationally irreducible curve with collinear support of degree $e$, excluding the axes. At **every** torus intersection with the Fermat curve, of residue degree $d$, at least one of
$$
                 d\le e,\qquad p\mid d,\qquad (p-1)\mid d
$$
holds. In particular there are no points at all with $e<d<p-1$. This includes simple intersections and curves of unbounded coefficient height.

Indeed such an equation in the Laurent ring is, up to a Laurent monomial, an irreducible polynomial in the primitive character $X^rY^s$, with $\gcd(r,s)=1$. At a point put $\alpha=x^r y^s$ and $k=\mathbb Q(\alpha)$. Let $w=\max(|r|,|s|,|r+s|)$. Each geometric component $X^rY^s=\sigma\alpha$ has projective degree $w$: the positive and negative parts of the homogeneous exponent vector $(r,s,-r-s)$ each sum to $w$. These distinct components account for the whole curve, so $[k:\mathbb Q]w=e$. Set $u=x^p$, $v=y^p=1-u$ and $M=k(u)$. Then
$$
                         u^r(1-u)^s=\alpha^p.
$$
The map $U\mapsto U^r(1-U)^s$ has orders $r,s,-r-s$ at $0,1,\infty$ and hence degree $w$. Thus $[M:\mathbb Q]\le e$. Choose integers $a,b$ with $rb-sa=1$ and put $t=x^a y^b$. The change of torus coordinates $(x,y)\leftrightarrow(\alpha,t)$ has integral inverse. The point field is $M(t)$ and $t^p=u^a v^b\in M$. If $p\mid[M(t):M]$, the middle alternative holds. Otherwise the norm and Bézout give a $p$th root $t_0\in M$ of $t^p$. If $t=t_0$ then $d\le e$. In every other case $t/t_0$ is a primitive $p$th root of unity, so $\mathbb Q(\mu_p)\subset M(t)$ and $p-1\mid d$. In particular when $d>e$ the full degree is either $p[M:\mathbb Q]$ or $[M(\mu_p):\mathbb Q]$. In the cyclotomic case $(\alpha,t_0)$ gives another Fermat point over $M$: its two torus coordinates differ from the originals by $p$th roots of unity, using the inverse monomial change. Thus if $e<D(p)$, every non-torsion intersection on this entire family has degree divisible by $p$. Equivalently, at a point of degree coprime to $p$ and not divisible by $p-1$, each primitive character $\alpha=x^r y^s$ satisfies $[\mathbb Q(x,y):\mathbb Q(\alpha)]\le w$. No condition $p>e^2$ is needed. [Norm descent in Lean](../line-irreducibility/PowerImage.lean)

For example at $p=29$ this excludes degrees $3$ through $27$ on *every* rational conic of collinear support, including $XY=aZ^2$ with $a\in\mathbb Q^\times$. In that particular family a quadratic point would satisfy $x'=y$ for its nontrivial conjugation: $u$ and $1-u$ are the roots of $U(1-U)=a^{29}$. If $u$ were rational, norm descent and the absence of $\mu_{29}$ from a quadratic field would make both coordinates rational. Otherwise conjugation interchanges the powered coordinates and uniqueness of their roots in the quadratic field gives the assertion.

## Heights of a repeated point

Write $d=[\mathbb Q(x,y):\mathbb Q]$, $N=\binom{e+2}{2}$, and $\eta=h([1:x:y])$ with absolute logarithmic height. Suppose $d>e^2$ and the intersection multiplicity at $(x,y)$ is at least two. The curve $F$ is smooth there: a nonzero partial derivative of smaller degree cannot vanish on the orbit by Bézout. Rational irreducibility suffices since a common geometric component with another rational polynomial brings all its conjugates. At this smooth tangency the two affine derivatives cannot vanish individually, since the Fermat gradient has two nonzero entries. Put $R=xF_x+yF_y$. Differentiation and the original equation give $x^{p-1}F_y=y^{p-1}F_x$ and $y^{p-1}R=F_y$. Writing $H$ for the largest absolute coefficient of $F$ gives
$$
 (p-1)h(y)\le e\eta+\log(eNH).
$$
Indeed $F_y,R$ have coefficient sums at most $eNH$, and at a finite place the coefficients are integral. Also $\eta\le h(y)+\log(2)/p$ place by place.

Degree-$e$ monomials evaluated on the conjugates of the point have exactly one linear relation up to scaling. Over $\mathbb Q$ this follows again from Bézout and $d>e^2$; scalar extension of the evaluation into the residue field gives the geometric evaluation matrix. Select $N-1$ independent rows. Their signed maximal minors represent the coefficients of $F$. At infinity each minor is at most $(N-1)!$ times the product of the row height maxima; at finite places the factorial is unnecessary. All conjugates have the same absolute height. Thus
$$
       \log H\le e(N-1)\eta+\log((N-1)!),
       \qquad (p-1-eN)\eta\le\log(2eN!).
$$
This is a finite inequality, independent of the height of the moving coefficients.

If the coordinates are multiplicatively independent, Corollary 1.6 of Amoroso and Viada gives $\eta\ge 1/[\sqrt d\,(33600\log(3d))^{18}]$. In particular the following explicit test excludes a repeated point of degree $d>e^2$ with independent coordinates:
$$
          p>1+eN+\sqrt d\,(33600\log(3d))^{18}\log(2eN!).
$$
For $d<p$ the [rank-one divisibility theorem](../degree-reductions.tex) already guarantees independence. The test also applies beyond degree $p$. Since each repeated point has $2d\le ep$ by Bézout whenever $e<p$, the right side is $O_e(\sqrt p(\log p)^{18})$ for fixed $e$. [Amoroso–Viada, Corollary 1.6](https://doi.org/10.4171/CMH/256)

There is also an obstruction to even **one** smooth non-torsion tangency when the coefficients are specified. The derivative bound alone, without the interpolation determinant or $d>e^2$, gives $(p-1-e)\eta\le\log(2eNH)$. For two-dimensional support, $p>e^2$, $p\ge7$ and $p>1+e$, the orbit argument and $2d\le ep$ consequently imply
$$
 \log H\ \ge\ \frac{p-1-e}{\sqrt{ep/2}\,(33600\log(3ep/2))^{18}}-\log(2eN).
$$
For fixed $e$ and any $\delta>0$, every such auxiliary curve with $\log H\le p^{1/2-\delta}$ therefore has no smooth non-torsion contact at all for sufficiently large $p$. This includes fixed smooth curves and families whose coefficients grow with $p$.

The same determinant bounds the **total number** of smooth contacts. Suppose a two-dimensional support has more than $e^2$ distinct geometric smooth torus tangencies. Take the full set of them, which is Galois stable. Its evaluation matrix again has rank $N-1$: the rational kernel is one-dimensional by Bézout, and its scalar extension is the geometric kernel since the residue fields in characteristic zero are separable. Put $\eta_*$ equal to the greatest height of any point in the set. The minor estimate gives $\log H\le e(N-1)\eta_*+\log((N-1)!)$. Apply the derivative estimate to a point attaining $\eta_*$. If any contact is non-torsion, this maximum is positive and its coordinates are multiplicatively independent by the complete-orbit lemma. Each smooth contact of residue degree $d$ uses at least $2d$ of the intersection number $ep$. Therefore the assumed set is impossible once $p>e^2$ and
$$
       p>1+eN+\sqrt{ep/2}\,(33600\log(3ep/2))^{18}\log(2eN!).
$$
For fixed $e$ all sufficiently large primes meet this numerical test. If every smooth contact is torsion, only the two standard sixth-root points are possible. A singular point of $F$ has degree at most $e(e-1)$ by Bézout with a nonzero partial derivative, independently of $p$. Thus for $e=2$ the bound is four geometric smooth contacts for every moving rationally irreducible conic at sufficiently large prime exponent.

It remains to check curves with collinear support. Geometrically each component has equation $X^rY^s=\alpha$ with $\gcd(r,s)=1$, and $[\mathbb Q(\alpha):\mathbb Q]\le e$. Both $|r|,|s|$ and $|r+s|$ are at most $e$, by the same exponent hexagon. Vertical and horizontal components have no torus tangency. Otherwise logarithmic differentiation at a tangency forces $(x^p,y^p)=(r/(r+s),s/(r+s))$; if $r+s=0$ the sum could not be one. Thus
$$
                \alpha^p=r^r s^s/(r+s)^{r+s}.
$$
For $p>e$ the right side is not a $p$th power in $\mathbb Q$. Indeed $|r|,|s|,|r+s|$ are pairwise coprime, and at least one exceeds one. A prime dividing that integer gives a unique nonzero valuation term. Neither its signed coefficient nor its positive valuation is divisible by $p$, since the integer is at most $e<p$. Coprime-degree norm descent in $\mathbb Q(\alpha)$ gives a contradiction. Thus these curves have no torus tangencies at all for $p>e$. Combining this with the full-orbit result and the finite height test proves the claimed $e^2$ bound.

As a conditional consequence, even the much weaker assertion $D(p)\to\infty$ would imply that every fixed-degree rational auxiliary curve meets the Fermat curve transversely on its non-torsion locus for all sufficiently large primes, uniformly in the coefficients (for rationally irreducible auxiliary curves). The proof above of the degree bound itself uses no uniform $abc$ input.

The [PARI/GP checks](check_torus_contacts.gp) factor 416 rational monomial sections through exponent 29, test both the cyclotomic and degree-$2p$ alternatives, and verify the explicit orbit at the determinant boundary. Run `gp -fq -s 120M check_torus_contacts.gp`.
