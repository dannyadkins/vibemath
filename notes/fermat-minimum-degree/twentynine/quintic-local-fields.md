# A degree-145 point field with a compulsory index at seven

Write $s_2=XY+YZ+ZX$, $H=2X+3Y+Z$, and
$$
 G_0=s_2(X+Y)(X+Z)(Y+Z),\qquad G=G_0+14H^5 .
$$
The section of $X^{29}+Y^{29}+Z^{29}=0$ by $G=0$ is one simple closed point of degree 145. In its field $K$, the **field** discriminant has valuation 89 at seven. For every primitive integral generator $\alpha$ of $K$, $v_7([\mathcal O_K:\mathbb Z[\alpha]])\ge2$, and equality is attained. Thus the smallest possible discriminant exponent for a primitive integral polynomial is 93. A common integral-coordinate projection gives exponent 105. These statements and the following quintic exclusion use no class-number or height hypothesis.

More generally, every integral quintic agreeing with $G$ modulo 5 and 49 has **no** closed Fermat point of degree at most 27 at exponent 29. Agreement modulo 13 as well forces a single degree-145 point. This supplies a sieve on the coefficients of a prospective auxiliary quintic. The minimum for the entire Fermat curve at 29 is still undetermined.

## Three completions determine irreducibility

At seven the reduction of the auxiliary curve is the union of three cusp tangents and the conic $s_2=0$. On the Fermat curve each cusp tangent cuts out just its cusp with multiplicity 29. The other components miss that cusp. The three rational cusps are themselves lifts on the Fermat curve, and $G$ there has valuation one because $7\nmid H$. In the smooth formal disk the restricted quintic has constant of valuation one and reduction of order 29. Its Weierstrass polynomial is Eisenstein of degree 29.

In the chart $Z=-1$ the conic has $y=x/(x-1)$. Its intersection has parameter polynomial
$$
 (x-1)^{29}(x^{29}-1)+x^{29}.
$$
It has no points at $x=1$ or at infinity on the Fermat curve in characteristic seven. Modulo seven it factors as five doubled linear factors and eight distinct simple sextics. The five rational torus pairs $(2,2),(3,5),(4,6),(5,3),(6,4)$ have both Fermat partials nonzero. Keeping $x$ fixed and lifting $y$ on the Fermat curve modulo 49, the values of $G/7$ are $2,5,2,4,6$ modulo seven, respectively. Each disk therefore gives an Eisenstein quadratic. Each simple sextic gives one unramified local point of degree six. We have exhausted the intersection degree:
$$
   3\cdot29+5\cdot2+8\cdot6=145.
$$
Every factor is simple in characteristic zero. All three local calculations use only the quintic modulo 49. The tame different formula gives $3(29-1)+5(2-1)=89$.

Over $\mathbb F_5$ and $\mathbb F_{13}$ eliminate $y$ from the two equations in the chart $Z=-1$. The resultant is of degree 145 and squarefree at both primes. Thus it separates all 145 geometric points, each with unit leading coefficient for the resultant at that prime. Indeed every resultant root can be realized by a point because the first equation is monic in $y$; Bézout gives total length 145. The factor degrees at 5 are $19,23,103$. At 13 they are $2,2,9,13,119$. A rational factor has degree a subset sum at each prime. At 5 and 7 the common sums are $0,42,103,145$. Intersecting with the sums at 13 leaves $0,145$. For a varying quintic the same reductions give the same restrictions. [Exact finite-field certificate](quintic_local_fields.py)

## The smallest possible power-basis index

The eight ramified primes all have residue field $\mathbb F_7$. Every integral $\alpha$ takes the same residue at two of them, after the canonical identifications of these residue fields. At completions of ramification indices $e_i,e_j$ in this pair, every pair of conjugates of $\alpha$ differ by an element of $7$-adic valuation at least $\min(1/e_i,1/e_j)$: subtract the same integer representing their residue. Here and below $v_7(7)=1$. For a primitive $\alpha$, each local factor has full degree $e_i$ at these residue-degree-one primes. Their cross resultant has valuation at least $\min(e_i,e_j)\ge2$. In a product of local fields the index of the single generated order is the product of the individual indices times all cross resultants in absolute local index valuation. This follows from the discriminant-of-a-product identity. It proves the lower bound.

An explicit function attains it. Put $T=X/H$, $U=Y/H$ and $\theta=U+2(T^2+TU+U^2)$. The denominator $H$ is nonzero on all sixteen residue points: this is a direct check at the rational ones, and a rational line can meet the smooth conic in points of degree at most two. In the order of the three cusps $(0:1:-1),(1:0:-1),(1:-1:0)$ followed by the five torus pairs listed above, the residues of $\theta$ are
$$
 1,\ 2,\ 3,\ 0,\ 2,\ 4,\ 6,\ 5.
$$
The certificate checks that its differential along the Fermat curve is nonzero at all eight. Subtract its value at an unramified lift in the disk. The result is a uniformizer in the corresponding ramified field, because the local Fermat parameter is a root of an Eisenstein polynomial and the function has unit linear coefficient. Subtracting the integer residue representative gives the same valuation. At the eight sextic places the reductions of $\theta$ generate the residue fields and have pairwise distinct irreducible minimal polynomials. Thus the individual local orders are maximal. The only common residue is the value 2 for fields of degrees 29 and two. The valuations of their displacements are $1/29$ and $1/2$, so every cross difference there has valuation exactly $1/29$. Its resultant has valuation $58/29=2$. There are no other nonunit cross resultants. In particular $\theta$ generates the whole product over $\mathbb Q_7$, hence $K$ over $\mathbb Q$. Multiplying by an integer prime to seven clears its denominators at all other primes.

For comparison the projection $T$ generates the same field. Its monic local minimal polynomial has discriminant valuation 105. The [PARI replay](check_quintic_local_fields.gp) factors the exact resultant over $\mathbb Q_7$, verifies each ramified factor is Eisenstein after translation and each sextic is unramified, and checks the sum of their individual discriminant exponents. The corresponding projection index has valuation eight. This example illustrates the need for a [two-coordinate treatment of the different](../conic-exclusion/plane-critical-different.md).

## One quintic and infinitely many exponents

For every prime $p\equiv29\bmod42$, the same fixed $G$ has three totally ramified degree-$p$ local points and five ramified quadratic local points at seven. The five torus centers remain the same since $p\equiv-1\bmod6$. On the conic the derivative of $x^p+(x/(x-1))^p-1$ is $p x^{p-1}(1-(x-1)^{-(p+1)})$. Its zero at each of the five centers is simple since $7\nmid p(p+1)$. The first valuations agree with those for 29: on units modulo 49, exponentiation depends only on $p\bmod42$. At the cusps the contact order is $p$ and the constant digit remains nonzero. Consequently the discriminant sum for the distinct rational point fields has exponent at least $3(p-1)+5$ at seven. Each of these eight local points is non-torsion, since the torus torsion fields are contained in the cyclotomic field of conductor $6p$, which is unramified at seven. This assertion makes no claim about the irreducibility of the rest of the section at these other exponents.
