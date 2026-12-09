# Equations for all symmetric powers of a Fermat curve

Let $F_p\colon X^p+Y^p+Z^p=0$ and let $p$ be an odd prime. For any $d\ge1$, encode a degree-$d$ effective divisor by its ternary form
$$
 G(U,V,W)=\prod_{i=1}^d (X_i U+Y_i V+Z_i W)
$$
up to a common scalar. Rational divisors give rational projective coefficient vectors, including when conjugates have multiplicities.

**Equations.** For every $d$ there is an explicit system of homogeneous degree-$p$ integral equations in the $\binom{d+2}{2}$ coefficients of $G$ cutting out this symmetric power set-theoretically in characteristic zero. Its construction uses the Newton sums in three coordinate directions. In particular, one can test a form without factoring it into geometric linear factors.

**Conditional height bound.** For $p\ge11$ and $1\le d\le p-2$, assume the projective hyperbolic height assertion in the supplied *BombieriLangHeights.lean*. Every primitive integer coefficient of every such rational divisor has absolute value at most
$$
                             3^{\operatorname{ack}(21,p^2+7)}.
$$
This bound applies to all fields of definition of degree $d$ simultaneously. It replaces the unspecified height-procedure output in the [earlier fixed-prime reduction](../degree-reductions.tex). The bound is far too large to exhaust. The [local height obstructions](local-heights.md) go in the other direction and are independent of the supplied height inequalities.

## Construction and converse

Write $u=(U,V,W)$ and $E_{j,i}=[t^i]G(u+t e_j)$ for each coordinate unit vector $e_j$. The coefficients of $G$ can initially be indeterminates. For a nonzero $G$ put
$$
 L_{j,p}=(-1)^{p-1}pG^p[t^p]\log(1+\textstyle\sum_{i\ge1} E_{j,i}t^i/G).
$$
The Newton identities show that this is an integral polynomial. Explicitly, define $L_{j,k}$ successively by summing $(-1)^{i-1}E_{j,i}G^{i-1}L_{j,k-i}$ for $1\le i<k$ and adding $(-1)^{k-1}kE_{j,k}G^{k-1}$. The equations are the coefficients in $u$ of $\sum_j L_{j,p}=0$. Each has degree $p$ in the coefficients of $G$. The degree in $u$ is $p(d-1)$.

Over the rational function field in $u$, the normalized expressions $L_{j,p}/G^p$ add under multiplication of forms by the logarithm identity. For a product of linear forms $\ell_i$ the sum over the three directions becomes $\sum_i F_p(X_i,Y_i,Z_i)/\ell_i^p$. In particular all the required divisors satisfy the equations.

For the converse factor $G$ over an algebraic closure. At an irreducible homogeneous factor $B$ with multiplicity $m$, the only possible order-$p$ pole comes from the $m$ copies of $B$. Its coefficient after multiplication by $B^p$ and reduction modulo $B$ is
$$
                        m\sum_j (\partial_j B)^p .
$$
Indeed in the coefficient of the logarithm for $B$ only the product of $p$ first-order terms has denominator $B^p$. Thus the Gauss map $u\mapsto [\nabla B(u)]$ from the smooth locus takes values on $F_p$. If it is constant then all the tangents are the same line. Each smooth point lies on its tangent, so the component is that line. If the Gauss map is nonconstant, its image is dense in the Fermat curve. For $d<p$ this is already impossible by Riemann–Hurwitz and the plane genus bound. In arbitrary degree it singles out one possible nonlinear factor.

Indeed take a smooth generic point $u$ of $B=0$ and write $P=\nabla B(u)$. Euler's relation gives $u\cdot P=0$. Along the curve, $du\cdot P=0$ since $P$ is normal to the tangent direction. Consequently $u\cdot dP=0$. In characteristic zero a nonconstant map of curves is separable, so $P$ and a derivative in a local chart span the tangent line to $F_p$ generically. Thus $u$ is the tangent line of $F_p$ at $P$. Taking the closure identifies $B=0$ with the irreducible dual curve $D=F_p^\vee$. These equations are in homogeneous coordinates, with differentiation after choosing local representatives.

To eliminate $D$, also denote a reduced homogeneous equation for it by $D$, and put $N=\deg D$. Its points are the image of $[X:Y:Z]\mapsto[X^{p-1}:Y^{p-1}:Z^{p-1}]$ on $F_p$. All three coordinate vertices are outside the dual. On $W=0$ the image points are exactly $[1:t:0]$ with $t^p=1$. Multiplication of $V$ by a $p$th root of unity preserves the dual and permutes these points transitively, so the restriction has the same multiplicity $N/p$ at each. It follows that
$$
 D(1,t,0)=D(1,0,0)(1-t^p)^{N/p},\qquad
 D(1,0,t)=D(1,0,0)(1-t^p)^{N/p}.
$$
At $u=(1,0,0)$ the three normalized logarithmic contributions for $D$ are $N,-N,-N$. For the first, use $D(1+t,0,0)=D(1,0,0)(1+t)^N$. Thus their sum is $-N$. Each allowed linear factor contributes zero as a rational function. After subtracting those contributions, $m$ copies of $D$ would contribute $-mN$ at this vertex. Characteristic zero rules this out, proving the converse for every $d$. This evaluates the rational function for $D$ only, so it also works when $G$ vanishes at the vertex. Scaling the variables over the algebraic closure gives the same result for a nonsingular diagonal curve, with the corresponding weights in the three Newton sums.

The [Lean lemmas](ChowPoles.lean) check the cleared product identity and principal pole coefficient for arbitrary derivations, in the normalization $(p-1)!L_{j,p}$. The dual-curve argument is a manuscript proof.

The [exact verifier](chow_equations.py) first takes the squarefree part $G_0$ and tests $G_0\mid F_p(\nabla G_0)$. It restricts to parallel affine lines avoiding a zero at infinity and skips nonsquarefree fibers. If $e=\deg G_0$, each good line meets every degree-$h$ component in $h$ distinct points. More than $p(e-1)$ good lines certify divisibility by Bézout, component by component. Only finitely many fibers are nongood since the projection is finite and separable. For $e\ge p$ this test can admit the dual curve. To apply the vertex test, divide $G_0$ by $\gcd(G_0,\partial_U G_0)$, which removes exactly the factors independent of $U$. Once divisibility has passed these are the Fermat lines through $(1,0,0)$. The remaining product is nonzero at the vertex. A single Newton evaluation now detects the dual. The tests include the entire distinguished-line residual divisors at 11, 13 and 29, repeated components, and the degree-six dual of the Fermat cubic multiplied by a line through the vertex.

## Presentation size and height

Put $M=\binom{d+2}{2}$. For the universal form the coefficient sum norm of $G$ is $M$ and that of $E_{j,i}$ is at most $M d^i$. Expanding the truncated logarithm, each ordered composition $i_1+\cdots+i_s=p$ contributes coefficient $p/s$ in absolute value, times $G^{p-s}\prod E_{j,i_k}$. There are $2^{p-1}$ ordered compositions. Each of the defining equations therefore has integral coefficient sum norm at most $3p(2Md)^p$. For $d\le p-2$, $2Md\le p(p-1)(p-2)\le2^{p-1}$. The last inequality starts at $p=11$ and the left side grows by a factor $(p+1)/(p-2)\le2$ when $p$ increases by one. Since $3p\le2^p$, the norm is at most $2^{p^2}$.

In the supplied definition of *Arithmetic.ProjectiveHeights.HyperbolicWith*, take $g=p^2$, ambient projective dimension $M-1$, base field $\mathbb Q$, and parameter $\theta=0$. The equation for the latter parameter is the single linear monomial. The degree, coefficient-sum and dimension checks above are exactly the required presentation-size bounds. The equations are independent of $\theta$. The projective coefficient image is the symmetric product in its zero-cycle Chow embedding in characteristic zero. One can also justify the entire-curve test without a scheme-theoretic equation assertion: on the chart $G(u_0)\ne0$, coefficients of the split product expanded about $u_0$ are the elementary multisymmetric polynomials of the normalized points in an affine plane. They generate the permutation-invariant ring in characteristic zero, by polarization of Newton's identities, giving the standard embedding on these charts. [Rydh, §6](https://www.numdam.org/article/AIF_2007__57_6_1741_0.pdf)

Debarre–Klassen show that this symmetric product embeds in the Jacobian and contains no translate of a positive-dimensional abelian subvariety. The Bloch–Ochiai theorem excludes nonconstant entire curves in it. Any holomorphic map into its punctured affine cone consequently projects to a constant, precisely the first alternative in the supplied height assertion. Its bound evaluates to $\operatorname{ack}(21,g+1+6)$ because the base degree is one and its absolute discriminant is one. Rational projective logarithmic height is the logarithm of the largest primitive integer coefficient. This gives the asserted box. [Debarre–Klassen, §§3–5](https://arxiv.org/abs/alg-geom/9210004) · [Siu–Yeung, Bloch's theorem](https://people.math.harvard.edu/~siu/siu_reprints/siu_yeung_bloch_math_ann1996.pdf)

## Searching with two univariate polynomials

Put $t=-X/Y$, $s=-Z/Y$, so $t^p+s^p=1$. In a field of degree $d<p-1$, every element $a$ generates the same field as $a^p$. Indeed $[\mathbb Q(a):\mathbb Q(a^p)]$ is prime to $p$. The norm and Bézout identity recover a $p$th root in the smaller field, and the larger field contains no nonidentity $p$th root of unity. This also proves that any two degree-$<p-1$ preimages of a common nonzero $p$th power coincide. Hence each of $t,s$ generates the point field. The coefficients of their primitive minimal polynomials lie in the box above by restricting $G$ to the corresponding binary coordinate planes and removing the integer content.

For a monic rational polynomial $h$ write $P_h(T)=\prod_{h(a)=0}(T-a^p)$. List all primitive irreducible integer polynomials of degree $d$ with positive leading coefficient in the box and use their monic normalizations. A pair gives a point of this degree exactly when $P_h(T)=(-1)^dP_k(1-T)$. For the reverse implication, a root $\alpha$ of the left side has a unique preimage $t$ in its field, and $1-\alpha$ has a preimage $s$ in the same field. Discard $t=0,1$ and the minimal polynomial $T^2-T+1$. These remove the torus torsion pair and the finite cusps: for torsion coordinates $t^p$ and $1-t^p$ are complex units of modulus one, forcing $t^p$ primitive of order six, whose unique low-degree preimage is again primitive of order six.

The [bounded search](search_ratios.py) computes $P_h$ by the characteristic polynomial of multiplication by $a^p$. It tests both coordinate polynomials within a user-supplied box. For the universal height bound, searching in increasing degree through $p-5$ or $p-7$ suffices by the distinguished-line construction. The finite exception list for the predicted minimum has not been computed.

## Reproduction

Run the following in this directory with Python, python-flint and assertions enabled. The last command checks both ratio polynomials up to height one in degrees one through five.

```sh
python chow_equations.py
python osculating_conic.py
python degenerating_conic.py
python ratio_height.py
python contact_height.py
python search_ratios.py 29 5 1
```

Run `lake env lean ../../symmetric-equations/ChowPoles.lean` from `../thirteen/lean` using that directory's pinned toolchain.
