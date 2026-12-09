# Plane equations through a low-degree orbit on the Fermat curve

Write the Fermat equation as $X^p+Y^p+Z^p=0$ and put $L=X+Y+Z$. The five standard points are the three rational cusps and the two orderings of $(w,1-w,-1)$, where $w^2-w+1=0$. A plane equation through a closed point means a nonzero homogeneous form over $\mathbb Q$ vanishing on its entire Galois orbit.

**At exponent 29, every rational conic carrying a point of degree 11 through 23 has a cusp tangent as a component of its reduction modulo 29.** This covers double lines, pairs of lines meeting on $L$, and reductions containing $L$. The restriction uses the [regular-exponent specialization theorem](../cyclotomic-reduction/exponent-orbits.md). It is independent of the uniform height and odd-class-number hypotheses.

Assume in addition that $\mathbb Q(2^{1/29})$ has odd class number, as in the [symmetric-power descent](../twentynine/higher-divisors.md). The least degree of a rational plane equation through a hypothetical orbit of degree 12 is **three**. The cubic is unique, and its reduction is one of the three forms below. For a hypothetical orbit of degree 19 the least degree is **five**. Its degree-six monomials already span its point field after affine normalization. Neither calculation decides whether these orbits exist.

## Count roots on the Fermat curve when the auxiliary equation degenerates

Let $p\ge11$ be prime, $p\equiv5\pmod6$, and normalize $v(p)=1$. The following argument works over the maximal unramified base at a standard geometric center. In the cusp chart $(t,y,-1)$, take the branch $y$ near 1. At either of the other centers write $x=w(1+t)$, $y=(1-w)(1+z)$. There
$$
 (1+z)^p-1=w\big((1+t)^p-1\big),
$$
since $w^p=1-w$ and $-(1-w)/w=w$. At the cusp the right side for $z=y-1$ is $-t^p$.

Choose $\pi^{p-1}=p$. The polynomial $H(T)=((1+\pi T)^p-1)/(p\pi)$ has integral coefficients and linear coefficient 1. Its formal compositional inverse is integral and converges on $v(T)>0$. With $t=\pi T$, $z/\pi$ is $H^{-1}(wH(T))$ at the quadratic center and $H^{-1}(-T^p)$ at the cusp. This parametrizes every point for which both coordinate deviations have valuation greater than $1/(p-1)$. For a point of ramification index $e<p-1$ reducing to this center, both deviations have valuation at least $1/e$ after an unramified extension. The parameter distinguishes these points.

For an integral form $G$, write its restriction to this graph as $g(t)=\sum c_k t^k$. The coefficients lie in the unramified base by formal implicit inversion over its fraction field. The coefficients of positive index of $g(\pi T)$ belong to $\pi\mathcal O[[T]]$ by the preceding formulas. Consequently
$$
 v(c_k)\ge -(k-1)/(p-1)\qquad(k\ge1).
$$
In particular $c_k$ is integral for $k<p$, by discreteness in the unramified base. Suppose the first unit among these coefficients occurs at index $r\ge1$. On the disk $v(t)\ge1/E$ with $1\le E<p-r$, all terms beyond index $r$ have strictly smaller scaled norm than the $r$-th. For $r<k<p$ use integrality. For $k\ge p$ use $(k-r)/E>(k-1)/(p-1)$, which follows from $(k-p)(r-1)\ge0$. The scaled series converges. If $r=0$, the constant dominates on every disk $1/E>1/(p-1)$.

There are at most $r$ zeros in this disk, counted with multiplicity. Indeed scale to the unit disk in a finite extension. If the last coefficient attaining the largest norm has index $N$, division by a root $a$ in the disk lowers this index by one. The new coefficient at $n$ is $\sum_{j>n} c'_j a^{j-n-1}$ for scaled coefficients $c'_j$. This also proves the bound over all finite extensions. If $s$ conjugates reduce to one geometric center, each contributing completion has $e\le s$ since each residue embedding contributes $e$ geometric embeddings. In particular for $2s\le p-1$ the coefficients through index $s-1$ must all vanish modulo $p$. Otherwise the first unit would give a root bound strictly below $s$ with $E=s$.

At the cusp, the jets of orders less than $p$ are those of $G(t,1,-1)$. At a quadratic center, divide the displayed equation by $p$ and work modulo $t^p$. The coefficients of $((1+T)^p-1)/p$ through index $p-1$ reduce to the truncated $\log(1+T)$. Its inverse gives $1+z=(1+t)^w$ to this precision modulo $p$, where all binomial denominators involved are units. Thus the monomials $x^iy^j$ have jets proportional to $(1+t)^{i+jw}$. For a form of degree $h<p$ the $N=(h+1)(h+2)/2$ exponents are distinct because $1,w$ are independent over $\mathbb F_p$. If $N\le p$, the first $N$ jet rows are invertible over $\mathbb F_{p^2}$. After multiplying row $k$ by $k!$, these are evaluations of monic falling factorial polynomials of degrees $0,\ldots,N-1$ at distinct nodes. Every primitive conic therefore has $r\le5$ at each quadratic center. The [Lean lemmas](FermatDiskContact.lean) verify the tail inequality and the falling-factorial argument.

**A degree bound for varying prime exponents.** Let a closed orbit of degree $d$ reduce entirely to the five standard centers at $p\equiv5\pmod6$. Suppose it lies on a rational plane curve of degree $h\ge1$ whose primitive reduction contains none of the three cusp tangents. Put $N=(h+1)(h+2)/2$. If $N\le p$ and $d<p-(N-1)$, then
$$
                        d\le 3h+2(N-1)=h^2+6h.
$$
Indeed each quadratic center has capacity at most $N-1$. At each cusp the restriction to the tangent is a nonzero polynomial of degree at most $h$, so its capacity is at most $h$. Use $E=d$ in the root count. More locally, if a cusp has multiplicity $s>h$ and $s<p-h$, its tangent *must* divide the reduction of every degree-$h$ equation through the orbit. Thus for fixed $h$ this obstruction persists when both $d$ and $p-d$ grow, with no bound on the coefficients or smoothness assumption on the plane equation. The support hypothesis matters.

## Conics at 29

A closed point of degree below 24 specializes entirely to the five standard points by the [orbit calculation](../cyclotomic-reduction/exponent-orbits.md). If the reduced conic avoids the three cusp tangents $X_i+X_j=0$ as components, its restriction to each cusp tangent has order at most two. The root bounds above apply with $E=23$ at all five centers, including when the reduced conic is singular there.

If $L$ is not a component, the conic passes through at most two of the five collinear points. A rational conic containing one of the quadratic centers contains its conjugate. The total capacity is at most ten. If $L$ is a component, write the reduction as $L L'$ up to scalar. The order of $L$ is one at every center, at the quadratic pair because its derivative in $t$ is $w+(1-w)w=w+1\ne0$. If $L'=L$ the five capacities sum to ten. Otherwise $L'$ meets $L$ in one rational point. At a supported standard center this must be a cusp, where $L'$ has order one if it passes through the cusp and differs from its tangent. The sum is at most six. This proves the conic restriction.

## The unique cubic in degree twelve

By the descent, a degree-12 closed point is a full permutation pullback of a degree-two closed point on the quotient. Its reduction at 29 is permutation invariant. The possible multiplicities $(a,b)$, at each cusp and at each member of the quadratic pair respectively, satisfy $3a+2b=12$. None can occur on a conic, even with a cusp tangent component. For $(0,6)$ the bound of five at a quadratic center suffices. For $(2,3)$ and $(4,0)$ a conic has to contain $L$ since it passes through all three cusps. After division by $L$, all three cusps must still occur, forcing a second factor $L$. Its square has order two at every center, which is insufficient.

Let $s_1=L,s_2,s_3$ be the elementary symmetric forms. The point is off $L$, whose residual orbit has degree 24. In the quadratic quotient field put $B=s_2/s_1^2$, $C=s_3/s_1^3$. Then $B$ generates this field since $B\in\mathbb Q$ would give a rational conic. Write $C=uB+v$ with $u,v\in\mathbb Q$. The cubic $s_3-u s_1s_2-v s_1^3$ contains the orbit. Two independent rational cubics through it would have a common component by Bézout since $12>9$. Their rational gcd either contains the orbit, contradicting the conic exclusion, or its coprime residual factors still contain the orbit, contradicting Bézout. Hence the cubic is unique.

Equivalently one may search rational pairs $(u,v)$ for a quadratic irreducible factor of $N_{29}(1,B,uB+v)$ in the variable $B$, with $N_j$ the Newton sum in three variables. In the quadratic factor field the cubic $T^3-T^2+BT-(uB+v)$ must be irreducible with nonsquare discriminant. These conditions are also sufficient. Its three roots sum to one, give a Fermat point, and generate the splitting field in the normalized coordinates. That field contains $B$ and has degree six over $\mathbb Q(B)$, hence degree twelve over $\mathbb Q$. In the forward direction the six orderings over $\mathbb Q(B)$ are distinct, so its splitting field has degree six there. This gives a test with two rational parameters and a quadratic factor.

| $(a,b)$ | Primitive cubic reduced modulo 29, up to scalar |
|---|---|
| $(4,0)$ | $s_1s_2-s_3=(X+Y)(Y+Z)(Z+X)$ |
| $(2,3)$ | $s_1^3$ |
| $(0,6)$ | $s_1(s_1^2-6s_2)$ |

Indeed write the reduction as $A s_1^3+B' s_1s_2+C' s_3$. On the cusp tangent its jet is $A t^3-(B'+C')t$. At the quadratic pair $s_3$ is a unit and $s_1,s_2$ vanish. The first two rows follow. For the last row use $s_1$ as parameter. One has $s_2=5s_1^2+7s_1^5+O(s_1^6)$ modulo 29, as checked below. Thus vanishing to order six forces $C'=0$ and $A+5B'=0$.

## The first plane equation in degree nineteen

Use the [ordered-specialization theorem](../twentynine/ordered-specialization.md). At the prime of good reduction 59 the three patterns are $(1,8),(3,5),(5,2)$. A primitive equation through the orbit restricts to zero to the indicated orders on the smooth reduced Fermat curve. Indeed the chart over the unramified local ring has integral coefficients. Each distinct lift in a geometric disk gives a root of its restricted series. If the first unit coefficient has order $r<s$, at most $r$ roots can reduce there by the same disk argument, scaling to encompass the finitely many roots.

Every quartic through the five centers contains $L$ modulo 59. At each center $L$ has order one. For $(3,5)$ successively divide off three factors of $L$, since the five centers persist before each division and there are more centers than the remaining degree. The remaining line must pass through the conjugate pair to order two, forcing $L$, of order one. For $(5,2)$ divide off two factors using the five centers and two more using the three cusps. Order four at the cusps is insufficient.

For $(1,8)$ the residual cubic would need order at least seven at both quadratic centers. Put $u=x+y-1$, $v=xy-x-y$ in the chart $Z=-1$. The pair is exchanged by $x\leftrightarrow y$, and $x-y$ is a unit. Split the cubic into its symmetric part and $(x-y)$ times a symmetric polynomial of degree at most two. Both symmetric polynomials must have order at least seven, since swapping preserves the prescribed vanishing at both centers. Symmetric polynomials of degree at most three have the following basis:
$$
 1,\quad u,\quad u^2,\quad u^3,\quad v-5u^2,\quad u(v-5u^2).
$$
At 59 the expansion is $v=5u^2+14u^5+O(u^6)$. The six orders are $0,1,2,3,5,6$, so both symmetric polynomials are zero. This excludes a primitive quartic. Conversely the 21 quintic monomials map into a 19-dimensional rational point field in an affine chart, so at least two independent quintics vanish.

For the expansions put $S=1+u$, $P=1+u+v$. Compute $T_0=2,T_1=S,T_j=S T_{j-1}-P T_{j-2}$. The equation is $T_{29}=1$. At 59 its derivative in $v$ at the origin is 29. Modulo 29 use $(T_{29}-1-u^{29})/29$ through order seven, whose derivative is 1. The omitted term has order 29 in characteristic zero. The earlier integral jets and the unit derivative of $u$ in the original parameter justify this truncation at 29. The [finite-field verifier](standard_contact.py) obtains the coefficients by successive substitution. It evaluates every monomial at the cusps and in the rank-two truncated algebra $x^2-Sx+P=0$ for the conjugate pair. At **both** primes and for all three patterns the ranks in degrees one through six are
$$
                    3,\ 6,\ 10,\ 15,\ 18,\ 19 .
$$
For the good prime, the integral lattice of rational form relations is saturated and its reduction lies in the kernel of this jet matrix. Thus these are lower bounds for the corresponding characteristic-zero ranks. In particular the sextic monomials span the point field, and the quintic space of relations has dimension two or three. Run `python standard_contact.py` with python-flint. The analytic parametrization, the application of the earlier descents, and the geometric conclusions above are manuscript proofs.
