# A rank obstruction to sextic Fermat points at 29

Let $Y=F_{29}/S_3$, let $C,W$ be its rational cusp and cube-root orbits, and put $k=\#Y(\mathbb Q)-2$. For $r=2,3,4,8$ write $A_r$ for the Jacobian of the smooth cyclic quotient $H_r:v^{29}=t(1-t)^r$.

**Computer-assisted proof draft.** One has $k\le3$. For each $r$,
$$
  \operatorname{rank} A_r(\mathbb Q)\ \ge\ 1+\min(k,b_r),
  \qquad (b_2,b_3,b_4,b_8)=(4,2,3,3).
$$
In particular, if *any one* of the four ranks is one, then $Y(\mathbb Q)=\{C,W\}$. The known bound $\operatorname{rank}A_2(\mathbb Q)\le4$ yields the unconditional bound of five rational quotient points. Any additional point would force rank at least eight on $\operatorname{Jac}(Y)(\mathbb Q)$, since the product correspondence to the four factors is an isogeny. [Four cyclic factors](../twentynine/permutation-quotient.md) · [Rank bound from McCallum and Shu](README.md#independent-differences-in-a-residue-disk)

Assuming that $\mathbb Q(2^{1/29})$ has odd class number, $k$ counts **all** sextic closed points on $F_{29}$. At most three occur. If one of the four ranks is one, then the [symmetric-square calculation below](#the-same-rank-condition-excludes-degree-twelve) gives $D(29)\ge16$ under that class-number hypothesis. Determining the ranks or these points unconditionally remains open in this draft. [Orbit classification](../twentynine/higher-divisors.md)

## Two rational divisor classes with computable logarithms

The map $f_r:F_{29}\to H_r$ is given by $x=-X/Z$, $y=-Y/Z$, $t=x^{29}$ and $v=xy^r$. Write $I,T_0$ for the points of $H_r$ over $\infty,0$. Put $T=[T_0-I]$, so $29T=0$. The image of the two standard quadratic points gives a rational degree-two divisor $G+2I$. Its $t$-coordinates are the roots of $h(t)=t^2-t+1$. If $P\in Y(\mathbb Q)$, write $D(P)=[(f_r)_*\pi^*P-6I]$ for the degree-zero class from its permutation fiber. Both classes are defined over $\mathbb Q$.

The three rational disks of the smooth coarse model at two are centered mod two at $C,W,U=(0,1,1)$. At $U$ normalize to $b=c=u$. The cubic of ordered coordinates is $z^3-sz^2+uz-u$ and $s$ is implicitly determined by $u$. For every odd $u$ modulo four or eight solve $N_{29}(s,u,u)=0$ with $s$ even. The cubic splits over the unramified cubic ring because its reduction $z^3+z+1$ is separable and irreducible. In the six ordered triples the $t$-values have six distinct reductions. Their monic polynomial $h(t)$ thus records the six unramified sections for $D(P)+6I$. On the curve the branch $v$ is determined by Hensel lifting at its residue value. [Good reduction and coordinates](README.md#the-integral-quotient-at-two)

For a cyclic factor write $K_i=\ker(A_r(\mathbb Z_2)\to A_r(\mathbb Z/2^i))$. For either $E=G$ or $E=D(P)$ in the free disk, the table gives a shift $a$ such that $565E+aT\in K_1$. Doubling gives $B_E=1130E+2aT\in K_2$. The factor $565=(2^{14}+1)/29$ is a convenient odd multiplier. Neither the prime-to-two torsion group order nor saturation of any rational subgroup is required. The last three columns give the digits of $B_E$ in $K_2/K_3$ as bit masks.

| $r$ | Shift for $G$ | Shift for $D$ | $B_G$ | $B_D$, $u=1\bmod4$ | $B_D$, $u=3\bmod4$ |
|---|---:|---:|---:|---:|---:|
| 2 | 19 | 26 | 11087 | 9839 | 4930 |
| 3 | 1 | 19 | 9075 | 11940 | 6575 |
| 4 | 12 | 25 | 9313 | 15001 | 13734 |
| 8 | 13 | 27 | 13875 | 5389 | 15083 |

Write $h_j=\lfloor rj/29\rfloor$. Bit positions, starting at zero, correspond to the regular differentials
$$
  \omega_j=(1-t)^{h_j}dt/v^j,
  \qquad 1\le j<29,\quad j+(rj\bmod29)>29
$$
in increasing order of $j$. At zero and one these differentials have nonnegative order by the local ramification index 29. The displayed inequality is precisely regularity at infinity. They are linearly independent by their distinct characters, and their number is the genus 14. They give an integral basis locally at two, by the same calculation on the smooth special fiber. The digit of any element of $K_i$ pairs with these forms in the tangent space of the Jacobian. For $i\ge2$ this equals its logarithm divided by $2^i$ modulo two, since higher terms of the formal logarithm have strictly greater valuation. This last statement also follows by integrating a regular invariant differential along a straight line in integral formal coordinates.

## Computing a digit without a Mordell–Weil basis

For depth $i=1,2$ take modulus $2^{i+1}$, multiplicity $m=565\cdot2^{i-1}$ and cusp shift $a'=2^{i-1}a\bmod29$. Set $H=h^m$ and $M=\deg H+a'$. Search in $L(M I-a'T_0)$ for a section vanishing along the given torus branches modulo $H$. The basis is
$$
 t^e v^j/(1-t)^{h_j},\qquad
 e\ge0,\quad 0\le j<29,\quad
 29e+(r+1)j-29h_j\le M,\quad 29e+j\ge a'.
$$
Completeness follows by separation of the $v$-characters over an unramified extension and by the distinct pole orders at infinity, exactly as in the [exponent-thirteen computation](README.md#thirteen-a-rank-one-cyclic-quotient). The divisor to be tested has degree zero, so a primitive null vector is equivalent to principality over each truncated base.

In the ring $(\mathbb Z/2^{i+1})[t]/h^m$ write $f=2$ for the quadratic support and $f=3$ for the union of two cubic places. Every unit has order dividing $(2^f-1)2^{\lceil\log_2 m\rceil+i}$. This follows by reducing first modulo two and then modulo the squarefree polynomial $h$; the two kernels are killed by $2^i$ and $2^{\lceil\log_2 m\rceil}$, respectively. The unique $29$th root of $t(1-t)^r$ in this ring is computed by exponentiating with the inverse of 29 modulo that exponent. Each evaluation matrix has one-dimensional kernel modulo two. The verifier lifts a section $F$ until it is principal modulo $2^i$ and checks that no primitive lift exists modulo $2^{i+1}$. All binary lifts of a generator give the same existence test because a change by the mod-two kernel rescales the generator by a unit.

For the actual tangent vector evaluate the lifted section to precision $h^{2m}$, with coefficients modulo $2^{i+1}$. Divide by the monic $H$, obtaining $F=H V+R$. Let $E=R/2^i\bmod 2$ and write $\bar V$ for the reduction of the quotient. It is a unit modulo $H$ because the mod-two section has exactly the prescribed zeros. In local trivializations, the obstruction to lifting the divisor's trivialization across this square-zero thickening is represented, up to sign, by the principal part $E/(H\bar V)$. In detail, outside the torus support use the lifted section divided by the prescribed zeros and poles as a trivializing function. Near a support point use its regular unit factor $V$ after dividing out the local equation $H$. Their quotient on the overlap is $1+2^i E/(H\bar V)$. The cusp and infinity conditions were already imposed on the lifted section. Thus there are no principal parts left at those points. Changing the section changes the cocycle by a coboundary. Serre duality pairs this class with a regular differential by summing residues. [Tangent space of the Picard functor](https://math.stanford.edu/~conrad/248BPage/handouts/pic.pdf)

Reduce $E\bar V^{-1}(1-t)^{h_j}v^{-j}$ modulo $H$ in characteristic two to the polynomial $L_j$ of degree below $\deg H$. The branch is étale in $t$. The sum of residues of $L_j\,dt/H$ over all support roots is its coefficient at infinity with sign reversed, namely $[t^{\deg H-1}]L_j$. This gives the bits in the table. All four lifts of $u\bmod8$ are checked. A separate consistency check computes the first Kummer digit modulo four and compares its double with the direct computation modulo eight. In this basis Cartier kills $\omega_j$ for even $j$ and even $h_j$, and otherwise sends it to $\omega_{(j+29(j\bmod2))/2}$. This follows by writing off the square factors in the displayed differentials. The observed second digit agrees with the identity plus the dual Cartier operator on the first. The point bound uses the direct depth-two computation.

## Using the known logarithms in the interpolation test

The [within-disk interpolation lemma](README.md#independent-differences-in-a-residue-disk) also permits prescribed global logarithms as extra rows. Specifically, append the mod-two rows for $\log B_E/4$ to the prefix-jet matrix. If the rows are independent, choose integral forms giving the exact prescribed jets and normalized global pairings over $\mathbb Z_2$, by a unit minor. The interpolated difference matrix together with the global pairings then has an identity minor modulo two. These rows detect independent rational logarithms over $\mathbb Q_2$.

The pullback of $\omega_j$ on the Fermat curve is $29 x^{28-j} y^{29h_j-rj}dx$. Under the correspondence its trace is the alternant with weights $(29-j,29-(rj\bmod29),j+(rj\bmod29)-29)$. Passing to the coarse quotient divides the alternant by the Vandermonde and yields the Schur numerator described in the [block calculation](../twentynine/block-counts.md). More explicitly, pullback to the Fermat curve uses its plane residue $dx/(29y^{28})$, giving the common scalar $29^2$, with possible signs from ordering and chart conventions. On the free $s=1$ chart the Jacobian of the elementary symmetric coordinates is exactly the Vandermonde when restricted to the sum-one plane. Thus these scalars are units at two also for the integral weighted residue description at the axes. Their reductions are one, which matters when comparing with a logarithm computed in the original $\omega_j$ basis. Multiplying all jet expansions in a disk by a common unit preserves the row span of each complete prefix.

Select $l$ points beyond $C,W$. Include $B_G$ as one rational logarithm. If the free disk is occupied by the selected points, choose one of them for the anchor $B_D$ and include it as a second logarithm. Take differences of all other points from one reference in their own disk. There are $l$ differences if the free disk is empty and $l-1$ otherwise. The finite calculation tests every distribution for $1\le l\le b_r$. In each case it proves at least $1+l$ independent rational logarithms.

There is one configuration requiring more than the full-prefix test at $r=2$: four additional points in the free disk. Put $z=u-1$ and write $e_1,e_2,e_3$ for the first three elementary symmetric functions of the four even $z_i$. Let $a_i$ be the row of true differential coefficients of $z^i dz$. If $4\mid e_1$, the three scaled nonconstant interpolation rows modulo two are $a_0,a_1,a_2+(3e_1/4)a_3$. For $n>3$ the coefficient of $z^i$ in the interpolating remainder of $z^n$ has valuation at least $n-i$. This removes every $n>4$ term at this precision, and the degree-four remainder gives the displayed correction. Including the two anchors gives rank five in every such case.

If $e_1\equiv2\pmod4$, multiply the third interpolation row by an additional two to make it integral. The three rows modulo four are then
$$
  a_0+(e_3/4)a_3,\qquad a_1-(e_2/2)a_3,\qquad 2a_2+(3e_1/2)a_3 .
$$
Here all $n\ge5$ contribute zero modulo four by the same bound after scaling; explicitly $n-i+v_2(i)+\mathbf 1_{i=3}-v_2(n)\ge2$ for $i=1,2,3$ and $n\ge5$. The expressions depend only on the multiset of $z_i\bmod8$.

For the actual coefficient rows in this calculation the common residue multiplier is $u/\partial_s N_{29}(s,u,u)$, up to an overall sign. The program solves for $s$ modulo four through degree three in $z$. It restores the individual signs of the Schur numerators. For a weight $(a,b,c)$ in its original order the factor is $(-1)^c$ times the sign of sorting the triple: substitution of $x=-X/Z,y=-Y/Z$ into the differential gives $(-1)^{a+b-29}=(-1)^c$, and alternation gives the sorting sign. The common factor $29^2$ is one modulo four. Any common sign changes the spans by a unit.

Compute the global row $\log(2B_G)/8$ modulo four using the same divisor method, now with a section principal modulo eight and evaluated modulo 32. The ideal $8(\mathbb Z/32)$ is square-zero; its tangent coefficients are in $\mathbb Z/4$. The residue computation above applies after replacing $E=R/2^i\bmod2$ by $E=R/8\bmod4$ and inverting the unit modulo four. The formal logarithm agrees with the square-zero tangent vector at this precision: terms of degree $j\ge2$ in the integral have valuation at least $3j-v_2(j)\ge5$. In the indicated basis the row is $(3,3,1,3,2,0,1,0,3,3,2,1,2,1)$ up to overall sign. Adjoin this to the three interpolation rows. There is one binary dependence. Add its indicated rows and divide by two, retaining the new binary digit from the modulo-four calculation. The resulting binary span has dimension four and excludes both possible $B_D$ rows. This is checked for every multiset of four even residues modulo eight with $e_1\equiv2\pmod4$. The five independent logarithms contradict the rank bound at $r=2$.

Run the [certificate](rank29.py) with NumPy and python-flint. The local algebra, comparison to global rank and application of published theorems are manuscript arguments pending independent review.

```sh
python rank29.py
```

## The same rank condition excludes degree twelve

For **each** $r=2,3,4,8$, if $A_r(\mathbb Q)$ has rank one, the rational effective divisors of degree two on $Y$ are exactly $2C,C+W,2W$. Consequently, under the odd class-number hypothesis, a rank-one proof on any one of the four factors gives **$16\le D(29)\le24$**. The upper endpoint comes from the distinguished line. Equivalently, either a degree-six or a degree-twelve closed point would force all four ranks to be at least two. The rank-one premise is additional to the supplied results. [Degree classification through fifteen](../twentynine/higher-divisors.md)

Write $A_G=565G+aT$ and $B_G=2A_G$ as above. For a rational class in $K_1$ its digit modulo four is zero or that of $A_G$. At depth $i\ge2$ a first nonzero digit must equal that of $B_G$. Indeed the rational torsion on $A_r$ has odd order, and a rank-one group has a cyclic image in these formal layers. The first-level generator is primitive there because its digit is nonzero. Its double is primitive at the second level, and doubling preserves the subsequent initial digits. Equivalently, on $K_1$ the normalized rational logarithms $\log/2$ lie in the $\mathbb Z_2$-line generated by $\log(B_G)/4$, whose residue is nonzero. The logarithm is integral after dividing by two, as follows by integration in formal coordinates. [Gross–Rohrlich, Theorem 1.1](https://doi.org/10.1007/BF01403161)

The correspondence $D:Y\to A_r$ on points extends over $\mathbb Z_2$ by the Néron mapping property and induces the sum morphism on the symmetric square. Apart from $C,W,U$ there is one quadratic residue place $V$. On $s=1$ it consists of $(b,c)=(0,\omega),(0,\omega^2)$ with $\omega^2+\omega+1=0$ in $\mathbb F_4$, by enumerating the weighted model over $\mathbb F_4$. Thus there are seven residue divisors of degree two.

- At $2C,C+W,2W$ subtract the displayed rational divisor as reference. On a pair of distinct disks the differential consists of the two constant rows. In the double disk at a point with expansion $\sum a_i z^i dz$ use elementary symmetric coordinates in the two $z$'s. The row vectors of the differential are $a_0,-a_1$. This follows by differentiating the symmetric trace of the integral, or by the Newton identities. It holds integrally since the morphism on the symmetric square is regular. In all three cases these two rows are independent of the allowed digit at the first layer and at subsequent layers. Taylor expansion of the integral morphism shows a first nonzero parameter digit is impossible.
- At $C+U,W+U$ the two local points are individually defined over $\mathbb Q_2$. Subtract the rational $D(C)$ or $D(W)$ from their total image, multiply by 565 and add the free cusp shift. The resulting rational class in $K_1$ has digit $A_U$ or $A_U$ plus the constant row at the standard center. Here $A_U$ is the computed first digit at the free lift modulo four. The program checks independence of $A_U$, the standard row and $A_G$ for each lift.
- At $V$ enumerate its four lifts over the unramified quadratic ring modulo four, up to conjugation. Both cubics of coordinates split in the unramified quartic ring. The twelve coordinate permutations of the two triples give twelve distinct $t$-residues. Compute the shift and the digit of $565D(V)+aT$ using the same branch polynomial and residue calculation as above (here $D(V)$ means the sum at both points). The shifts for $r=2,3,4,8$ are respectively $24,12,20,4$. Each digit lies outside $\{0,A_G\}$.

The double free disk $2U$ requires one more digit. Use the local center $u=1$ on $Y$ and set $z_i=u_i-1$. Write $(z-z_1)(z-z_2)=z^2-2e z+2f$ with $e,f\in\mathbb Z_2$. This includes ramified pairs and double points. Put $L(T)=eT-fT^2$. The normalized power sums satisfy the coefficientwise identity
$$
\sum_{n\ge1}\frac{z_1^n+z_2^n}{2n}T^n
=-\tfrac12\log(1-2L(T))\equiv L(T)+L(T)^2+2L(T)^4\pmod4.
$$
Indeed the coefficient on $L^j$ is $2^{j-1}/j$. Only $j=1,2,4$ survive modulo four. For $j\ge5$ the inequality $j-1-v_2(j)\ge2$ is checked in [Lean](Interpolation.lean) as `symmetric_log_tail`. The integrals converge because the two roots have positive valuation. If the true differential rows at the center are $a_i$, the normalized logarithm of the image of the pair, multiplied by 565 and given twice the free cusp shift, is therefore
$$
 2\,\frac{\log B_U}{4}
 +565\sum_{n=1}^8 a_{n-1}[T^n](L+L^2+2L^4)\pmod4 .
$$
Here $B_U$ uses the center at $u=1$. Its binary digit suffices for the first summand. A common sign in all local rows has no effect on the membership test since $2\log B_U/4$ is its own negative modulo four. For all sixteen pairs $(e,f)\bmod4$, the displayed vector lies outside the four multiples of $\log(B_G)/4\bmod4$. This excludes the last disk. The two-adic computation is unconditional; identifying the rational line containing all rational logarithms at this step uses the rank-one assumption.

Run the [symmetric-square certificate](quadratic29.py) in the same Python environment.

```sh
python quadratic29.py
```

## An explicit global descent target

Set $K=\mathbb Q(\zeta_{29})$, $\lambda=1-\zeta_{29}$. For each $r=3,4,8$, proving rank one is equivalent to exhibiting four independent elements of $\Sha(A_r/K)[\lambda]$ over $\mathbb F_{29}$. In fact Shu's formula at twist one gives
$$
\operatorname{rank} A_r(\mathbb Q)+\dim_{\mathbb F_{29}}\Sha(A_r/K)[\lambda]
=\begin{cases}6&r=2,\\5&r=3,4,8.\end{cases}
$$
His uniformizer differs from $\lambda$ by a unit. The known class $G$ has positive rank by its computed logarithm, so four classes suffice when the right side is five. The four residues $B\bmod29$ in Corollary 4.18 are $28,8,15,2$ respectively. They give functional-equation signs $+,-,-,-$ by Theorem 1.1. These signs select the three factors for which analytic rank one is possible. Establishing the four independent classes is open here. A higher descent would have to distinguish locally soluble covering classes from classes coming from global points. [Shu, Theorem 1.1 and Corollary 4.18](https://arxiv.org/pdf/1809.09285)

A separate [cyclotomic divisibility test](../twentynine/cyclotomic-depth.md) applies at 29 without determining these ranks. For each regular exponent it also identifies the dimension of the local closure of the rational Mordell–Weil group at the exponent prime.

## A conditional analytic rank certificate

For each $r=3,4,8$, assume the generalized Riemann hypothesis for the Jacobi-sum Hecke $L$-function of $A_r$. Then its analytic order at the center is exactly one. For $r=2$ the corresponding hypothesis gives order zero or two. The supplied ERH statement concerns Dedekind zeta functions. The functions here have nontrivial infinity type, so the GRH assumptions in this paragraph are additional. If the rank part of BSD also holds for just one of the three odd-sign factors, its rational rank is one under that factor's GRH. The preceding symmetric-square argument then gives $16\le D(29)\le24$ with the separate odd class-number hypothesis. An unconditional algebraic rank-one proof is still needed.

Put $R=16\log2$, $g(u)=\max(1-|u|/R,0)$ and let $\widehat g(t)=\int g(u)e^{itu}\,du$. Under the specified GRH the sum of $\widehat g$ over zero ordinates bounds the central order times $R$, because $\widehat g(t)=R(\sin(Rt/2)/(Rt/2))^2\ge0$ on the real axis. The gamma factor in the original weight-one normalization is $\Gamma_{\mathbb C}(s)^{14}$, with center $s=1$. The conductor $N$ is at most $29^{29}$: the Hecke character over $\mathbb Q(\zeta_{29})$ has conductor dividing the square of its prime above 29, and the field discriminant has absolute value $29^{27}$. The character ramifies at 29, so the local Euler factor there is one. The root numbers are those above. [Shu, §§2–3, in particular Lemma 3.10](https://arxiv.org/pdf/1809.09285)

Write $a_{q^j}$ for the trace of the $j$th power of arithmetic point-counting Frobenius, so $a_q=q+1-\#H_r(\mathbb F_q)$ at good primes. The explicit formula in unitary normalization, divided by $R$, gives the following upper bound on the analytic order:
$$
\frac1R\left[
29\log29-28(\log(2\pi)+\gamma)+\frac{28\pi^2}{6R}
 -2\sum_{q^j\le 65536,\ q\ne29}
  \left(1-\frac{j\log q}{R}\right)\frac{a_{q^j}\log q}{q^j}
\right].
$$
Indeed the digamma expression contributes $28\int_0^\infty(1-g(u))/(e^u-1)\,du$ besides the displayed constant. Bound $1-g(u)$ by $u/R$ and use $\int_0^\infty u/(e^u-1)\,du=\pi^2/6$. This uses the compactly supported triangle in the prime sum, with the square-sinc test on zeros. [Bober's explicit-formula method](https://arxiv.org/abs/1112.1503)

The [certificate](analytic29.py) obtains the following strict upper bounds with ball arithmetic.

| $r$ | Upper bound | Root number |
|---:|---:|---:|
| 2 | 3.627 | $+1$ |
| 3 | 2.837 | $-1$ |
| 4 | 2.849 | $-1$ |
| 8 | 2.801 | $-1$ |

For split $q$ choose a generator and form the histogram $h_i$ of the discrete logarithms of $t(1-t)^r$ modulo 29 for $t\ne0,1$. The Frobenius eigenvalues are the conjugates of $-\sum h_i\zeta^i$. Thus powering the histogram polynomial modulo $X^{29}-1$ and taking the cyclotomic trace gives every required prime-power coefficient. At nonsplit $q$ the trace vanishes unless $29\mid q^j-1$: the 29th-power map is bijective on the field otherwise, giving $q^j+1$ points on the smooth cyclic curve with its unique point at infinity. Only $173^2$ remains within the cutoff, and direct enumeration in that quadratic field gives trace $-28\cdot173$ for each $r$. The certified strict inequalities and root-number parity give the asserted analytic orders. This calculation does not identify the Mordell–Weil rank with the analytic order. [Frobenius eigenvalues of the cyclic quotients](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1D332AE4B40CD23A866D796D8390F15F/S0008439500007888a.pdf/fermat-jacobians-of-prime-degree-over-finite-fields.pdf)

~~~sh
python analytic29.py
~~~
