# Degree gaps for Fermat points on auxiliary curves at the exponent prime

Let $F_p$ be the projective curve $X^p+Y^p+Z^p=0$ over $\mathbb Q$, and $L$ the line $X+Y+Z=0$. The degree of a closed point means the degree of its residue field over $\mathbb Q$. Reduce a rational auxiliary curve using a primitive homogeneous equation in the same plane coordinates.

**Unconditional local theorem, proof draft.** At exponent 29, no rational conic with smooth reduction modulo 29 contains a closed Fermat point of degree 11 through 26. On every such conic the only possible degrees from 5 through 26 are **6, 8 and 10**, and all three require the single reduction
$$
             (X+Y+Z)^2=6(XY+YZ+ZX) \quad\text{over }\mathbb F_{29}.
$$
The possible degrees are necessary local conditions. The result applies uniformly to all rational lifts, with no bound on their coefficients. It also excludes degrees 5 through 26 on many conics with singular reduction, as specified below. The [exponent-prime logarithm argument](../exponent-logarithms/) treats the unrestricted minimum at 29.

At every prime $p\ge11$ the small global factors of a rational conic with smooth reduction have **total degree at most ten**, counting intersection multiplicities, where small means degree $<p-2$. If $p^2\mid 2^{p-1}-1$, omit the three reductions $X_i^2=4X_jX_k$ from this assertion. In fact any degree in $[7,p-3]$ must be 8 or 10 and requires both $p\equiv5\pmod 6$ and the same symmetric conic as above, with the same caveat at base-two Wieferich primes. For smooth plane curves of degree $e\ge3$, the corresponding bound is $e(e^2+1)$ in degrees $<p-e$, whenever $p>2(e^2+1)$.

## The large local branch

Write $C$ for the primitive model of the auxiliary curve. Its special fiber meets $F_p$ on $L$, since the reduced Fermat equation is the $p$th power of the linear equation. At each closed center $z\in\bar C\cap L$ let $f$ denote its residue degree and $m$ its intersection multiplicity with $L$ after unramified base extension. Then $\sum_z fm=e$. Assume for now that $\bar C$ is smooth at every center and contains no component of $L$. Use a unit chart $(x,y,-1)$ at $z$, permuting the three coordinates first if needed. Smoothness gives a completed parameter disk $\mathcal O_f[[T]]$ over the degree-$f$ unramified extension of $\mathbb Q_p$. Take its origin at any integral lift of $z$.

Set $H=x^p+y^p-1=\sum h_jT^j$ on this disk. Its reduction has order $n=mp$. The reduction of $(H'/p)dT$ agrees modulo $T^{p-1}dT$ with the differential
$$
         \omega_z=z_x^p\,dx/x+z_y^p\,dy/y
$$
on the geometric component, omitting a summand if its coordinate vanishes at $z$. At a unit coordinate this follows from $x^p\equiv z_x^p\pmod{T^p}$ in characteristic $p$. At a zero coordinate the omitted term vanishes to order at least $p-1$.

Suppose $r=1+\operatorname{ord}_z\omega_z<p$ and $2r<n$. The first positive coefficient of valuation one is $h_r$, since $1,\ldots,r$ are units. All $h_j$ for $j<n$ have positive valuation and $h_n$ is a unit. If $v(h_0)=1$, the Newton polygon has a single edge of width $n$ and height one. Otherwise its terminal negative-slope edge has width $n-r$ and height one. Indeed for $j<r$ the other finite heights are at least two, and $2(n-r)>n$; for $r<j<n$ they are at least one. The $p$-adic Weierstrass polynomial of $H$ has degree $n$ and the same negative slopes, since a unit series has weighted valuation zero at every strictly positive parameter valuation. A root on the height-one edge has valuation the reciprocal of its width. Its ramification index is divisible by the width, and there are exactly that many roots on the edge, counting multiplicity. They therefore form one simple totally ramified orbit over the unramified base. The remaining local multiplicity is at most $r$.

Descent to $\mathbb Q_p$ multiplies these degrees by $f$. The residue field of a lift contains the center field, whose unramified lift is unique, and the $f$ geometric center disks are Frobenius conjugate. Thus one local point has degree at least $f(mp-r)$ and the remaining local degree is at most $fr$. A global closed point decomposes over $\mathbb Q_p$ into local points whose degrees sum to its global degree. Across all global points of degree below the smallest large local degree, their **combined** degree with multiplicities is at most the sum of the small local contributions. [Lean checks of the terminal edge and the degree inequality](ConicDegreeGap.lean)

## Bounding the first nonzero differential

On a smooth plane curve of degree $e$, both coordinate ratios have degree at most $e$. The possible poles of $\omega_z$ are simple and lie on the three coordinate lines, at most $3e$ geometric points. The degree of a canonical divisor is $2g-2=e(e-3)$, so any nonzero $\omega_z$ has zero order at most $e^2$. [Plane-curve genus](https://stacks.math.columbia.edu/tag/0BYA) and [degree of the canonical divisor](https://stacks.math.columbia.edu/tag/0BY6)

Here is a nonvanishing test when $p>2e^2$. If the divisors of $x$ and $y$ are linearly independent over $\mathbb Q$, two rows of their order vectors have a nonzero minor of absolute value at most $2e^2$. Reducing it modulo $p$ shows that no nontrivial combination of their logarithmic differentials has zero residues at every pole. The two weights at $z$ cannot both vanish. Dependence would instead give a primitive monomial $x^a y^b$ constant on the geometric component. The zero set of this primitive relation in the torus is a translate of $\mathbb G_m$ (extend the exponent vector to an integral basis). The component is then rational. This rules out dependence for every smooth plane curve of degree $e\ge3$. On a smooth conic the only possibilities are the homogeneous binomials $X_i^2=\lambda X_jX_k$: homogenize the primitive binomial, cancel common monomials, and use smoothness and degree two.

At a rational, simple intersection in the torus the values of $\omega_z$ and $dx+dy$ agree at $z$, so $r=1$ by transversality. At a rational cusp take $(z_x,z_y)=(0,1)$, where $\omega_z=dy/y$. If $y$ is nonconstant, the contact order of $y-1$ is at most $e<p$, so $r\le e$. For any center with $fm\ge2$ and $r\le e^2+1$, the large degree is at least $p$ when $p>2(e^2+1)$: use $mp-r\ge 2p-r$ for $m\ge2$, or $f(p-r)\ge2(p-r)$ when $m=1$. The small total is at most $(e^2+1)\sum f\le e(e^2+1)$. This proves the higher-degree assertion and treats the nonbinomial conics.

For a binomial conic use the chart $y=a x^2$ where possible. At a torus center $\omega_z=(z_x+2z_y)^p dx/x$. The only vanishing case has $(z_x,z_y)=(2,-1)$, $a=-1/4$. This is a double intersection with $L$ and gives the three displayed exceptional binomial reductions up to permutation. The conic's parameter $x$ is a coordinate at every torus point. At a cusp the preceding degree-two argument applies in a unit chart. At the double center, the constant term for any unramified lift agrees with $2^p-2$ modulo $p^2$, because a change of lift by $p$ leaves a $p$th power fixed modulo $p^2$. Hence if $p^2\nmid2^{p-1}-1$, the whole local intersection is Eisenstein of degree $2p$. The conic bounds follow for $p\ge11$.

## Only one quadratic center can leave more than six degrees

Work over $\mathbb F_{p^2}$ at a center $(z,1-z)$ with $z\notin\mathbb F_p$, put $t=z^p$, $s=z+t$, $q=zt$ and $D=z-t$. Write $u=x+y-1$. Every conic through the center and its conjugate, with no component $L$, has the form
$$
            x^2-sx+q+(bx+c)u+du^2=0.
$$
At $u=0$ the coefficient of $x'$ in $xy\,\omega_z/du$ is $t-z$. In fact the whole numerator is $W=(t(1+u)-x)x'+(1-t)x$. Its constant term is $(b+1)z+c-q$, so $r\ge2$ forces $b=-1$ and $c=q$.

Write $x=z+\alpha u+\beta u^2+\gamma u^3+\cdots$. Comparing the conic coefficients gives
$$
 D\alpha=z-q,\qquad D\beta=\alpha(1-\alpha)-d,\qquad
 D\gamma=(1-2\alpha)\beta.
$$
The next two coefficients of $W$ are therefore
$$
       [u]W=2d-\alpha(1-\alpha),\qquad
       [u^2]W=(3\alpha+t-2)\beta .
$$
As $\alpha(1-\alpha)=-q(1-s+q)/D^2\ne0$, exactly one $d$ can give $r\ge3$. For this $d$ one has $\beta=d/D\ne0$. If also $r\ge4$, then $3\alpha+t=2$. The conjugate of $\alpha$ is $1-\alpha$, so adding the two conjugate equations gives $s=1$. Consequently $t=1-z$ and $3(z-q)=(2z-1)(1+z)$. Substituting $z^2=z-q$ gives $q=1$. The center must be the primitive-sixth-root pair, $p\equiv5\pmod6$, and $d=1/6$.

For the exact order in this case, put $D(u)=x-y$, $T=2z-1$ and $P=xy=1+u+du^2$. Then $T^2=-3$ and $D(u)^2=-3-2u+(1-4d)u^2$. Differentiating $x+y=1+u$ and $xy=P$ gives
$$
 2P D(u)\,\omega_z/du=D(u)(1+2du)-T(1+(1-2d)u).
$$
Multiply the right side by the expression with plus in place of minus, a unit at the center. The result is
$$
 -4(6d-1)u(1+u+du^2)+4d^2(1-4d)u^4.
$$
At $d=1/6$ this is $u^4/27$. Thus $r=5$ for the unique class and $r\le3$ at every other quadratic center. A double rational center contributes at most five small degrees, and two simple rational centers contribute at most four. A quadratic center contributes only even local degrees. This proves the uniform refinement. [Lean checks for the contact identities](ConicDegreeGap.lean)

## The residue computation at 29

In any chosen chart write
$$
 B_p(t)=\big(t^p+(1-t)^p-1\big)/p\in\mathbb Z[t].
$$
The constant term $h_0/p$ reduces to $B_p(z_x)$, since $y\equiv1-x\pmod p$ at an unramified lift. A nonzero first digit gives a single factor of degree $fmp$. At 29,
$$
 \gcd(\bar B_{29}(t),\,t^{29^2}-t)=t(t-1)(t^2-t+1).
$$
The quadratic is irreducible. Thus only cusps can contribute small degrees at rational centers. There are at most two distinct such centers and each has small degree at most two. The binomial double center is Eisenstein, as above.

A quadratic center that contributes has coordinates $(z,1-z,-1)$ with $z^2-z+1=0$, and its conjugate exchanges the first two coordinates. Neither can be at infinity since $L$ meets the coordinate lines at rational points. Put $u=x+y-1$. After scaling, every reduction through this pair is uniquely
$$
     x^2-x+1+(bx+c)u+du^2=0, \qquad b,c,d\in\mathbb F_{29}.
$$
Smoothness is equivalent to $3d\ne b^2+bc+c^2$ by the homogeneous determinant. The simple zero of $x^2-x+1$ lets us use $u$ as parameter. Write $x(u)=\sum x_i u^i$, $x_0=z$, and solve the displayed conic successively by dividing each residual by $-(2z-1)$. Since $z^{29}=1-z$, the numerator $xy\,\omega_z/du$ is
$$
           ((1-z)(1+u)-x)x'+zx.
$$
Its constant term vanishes exactly when $z^2+bz+c=0$, hence $(b,c)=(-1,1)$. The exact enumeration below also computes the next four coefficients and checks every smooth triple.

| First nonzero index plus one, $r$ | Smooth reductions |
|---:|---:|
| 1 | 23,520 |
| 2 | 27 |
| 5 | 1 |

The last triple is $(-1,1,1/6)$, precisely the symmetric conic in the statement. It has one closed residue center of degree two. Every local factor above it has even degree, with at most ten degrees left after the large factor of degree at least 48. Every other smooth reduction leaves at most four degrees below 27. This proves the claimed intervals.

**Some singular reductions.** Suppose the reduced conic is a pair of distinct geometric lines with their intersection off $L$. Omit reductions containing $L$ or any of the three cusp tangents $X_i+X_j=0$. Both centers are then smooth and simple. At a rational cusp the nonzero ratio $y$ in the cusp chart is nonconstant on its line, giving $r=1$. At a quadratic torus center, a nonzero logarithmic differential on the line has at most three simple poles and hence $r\le2$. If the two divisors are dependent, a noncoordinate toric line has equation $x=k$, $y=k$ or $y=kx$. In the first two cases the remaining logarithm has nonzero weight. In the third the weights sum to one. A coordinate line meets $L$ only at a rational cusp. This gives at most four small degrees and every large degree is at least $p-2$, also for $p\ge11$. When the node lies on $L$ or the reduction contains $L$, the smooth disk argument does not cover all centers. For a double cusp tangent, the [coefficient-prime degree criterion](tangent-powers.md) uses the depth of the deformation at each prime.

## Independent checks

Run `python conic_degree_gap.py` with python-flint. It computes the finite-field gcd, solves the implicit power series at all 23,548 smooth triples, and checks the unique exceptional reduction. It also tests the predicted order at both the distinguished coefficient and its neighbor for every nonrational quadratic center at the ten prime exponents from 11 through 43. Run `gp -fq < conic_degree_gap.gp` for five rational lifts. Among them a lift of the exceptional conic has local degrees 10 and 48, while its rational intersection polynomial is irreducible of degree 58. Thus a local degree 10 can actually occur there, and survives this local test even when no global point of that degree exists. From the pinned environment in `../thirteen/lean` run `lake env lean ../../conic-exclusion/ConicDegreeGap.lean`. The Lean file checks the Newton-edge inequality, the local-to-global degree arithmetic, and the symmetric equation. The geometric and local-field arguments above are a paper proof draft.
