# Matching the ordered Fermat points at 29 and 59

Write $C_X,C_Y,C_Z$ for the three rational cusps (the subscript denotes the zero coordinate) and $W$ for the sum of the two standard cube-root points. At 29 and 59 the two points of $W$ are distinct conjugates over the prime field.

**Computer-assisted proof draft.** Suppose $\mathbb Q(2^{1/29})$ has odd class number. For a closed point on $F_{29}$ of degree 16, 18 or 19, its entire ordered geometric reduction at 59 agrees, with multiplicities, with its reduction at 29, when the five standard points are identified. In particular only the standard cusps and the standard cube-root pair occur at either prime. There are other cusps and torus points in characteristic 59 obtained by multiplying coordinates by 29th roots of unity; determining the actual twists is necessary here.

In degree 19 the common reduction is exactly one of
$$
    a(C_X+C_Y+C_Z)+bW,\qquad (a,b)=(1,8),(3,5),(5,2).
$$
Each primitive integral minimal polynomial of a signed coordinate ratio has coefficient height greater than $10^{93}$. The existence of a degree-19 point remains open. The results below about the degree-nine power equation itself use no class-number assumption on $\mathbb Q(2^{1/29})$.

## Descent for a degree-nine parameter

For the curve modulo a coordinate transposition normalize its fixed coordinate to one, set $s=x+y$, $u=xy/s^2$, and define $L_0=2,L_1=1,L_j=L_{j-1}-uL_{j-2}$. We have $s^{29} L_{29}(u)=-1$. Let $h$ be the primitive integral minimal polynomial of $u$, of degree $d=8$ or 9 and with positive leading coefficient. The [degree-16](closed-disks.md) and [degree-18](degree-nineteen.md) proofs explain the reduction to this equation.

In both degrees the projective reductions of $h$ at 29 and 59 have exactly $a$ roots at zero, $b$ at one and $m$ at infinity, where $a+b+m=d$. Moreover the coefficient height of $h$ exceeds $3^{29}$. Here is the additional computation for degree nine.

Retain the [octic norm and unit descent](octic-descent.md), replacing $s^8h(1/s)$ there by $S(t)=t^9 h(1/t)$, evaluated at $t=2-\zeta_{29}-\zeta_{29}^{-1}$. At a pole at 29 of ramification index $e\le9$, the absolute pole order is at least $29/e-2\ge11/9>1$. Thus every omitted pole in the elementary symmetric sums still forces at least two factors of 29 in the integral coefficient with fewer than $m$ poles selected. This gives the same truncated unit logarithm modulo $t^{14}$; the field, its unit basis and the class number calculation are identical. At an integral place $e\le9<28$ the local 29th-power condition again requires reduction to a root of $(L_{29}-1)/29$.

Of 82 possible finite-root and pole patterns at 29, the interpolation test for $S$ at 59 preserves 55 standard patterns and one other pattern, with four poles and finite part $(U-1)g_4(U)$ modulo 29. For this last pattern $h\bmod59$, up to scalar, has six distinct linear factors and $U^2+51U+43$. In the quadratic residue field $L_{29}(U)=48U+43$ and
$$
             L_{29}(U)^{(59^2-1)/29}=57\ne1.
$$
This residue cannot become a 29th power in the residue field of a lift. The extra residue degree is less than 29, hence prime to 29. At this factor the residue is nonzero, so its local 29th root would give a 29th root of that residue. This excludes both sign choices. For each standard pattern the only projective reduction is the one matching the multiplicities at 29. [Two-prime verifier](octic_descent.py)

The remaining norm identity in the real cyclotomic field is $S(t)=t^m(1-t)^b\alpha^{29}$. With coefficient height at most $3^{29}$ the interval bound at the three vertices $(0,0),(9,0),(0,9)$ gives $\operatorname{Tr}(\alpha^2)\le231$. Exactly 6,730,759 integral vectors meet this bound in the trace lattice. Of these, 512 satisfy the sign condition at the fourteen primes over 59. Testing the high coefficients first at 233 and then over the integers leaves only the ten primitive polynomials $U^{9-b}(U-1)^b$ after the degree and height tests. Each is reducible. [Trace enumeration](octic_trace.py) · [Lean proof of trace-ball pruning](OcticTrace.lean)

## A global power condition for each coordinate pair

The following argument works at any regular $p\ge11$ for a rational effective divisor of torus points of degree $d\le p-1$ whose reduction at $p$ is supported on the five standard points. Suppose the cusp multiplicities are $c_X,c_Y,c_Z$ and each cube-root point has multiplicity $b$. Write $Q(T)$ for the primitive polynomial proportional to the conjugate product of $X+TY$, and put
$$
 B(T)=T^{c_X}(T-1)^{c_Z}(T^2-T+1)^b.
$$
If $c_Z\le(p-1)/2$, then for all $1\le i,j<p$,
$$
        \frac{Q(\zeta^i)B(\zeta^j)}{Q(\zeta^j)B(\zeta^i)}
             \in \mathbb Q(\zeta_p)^{\times p}.                          \tag{1}
$$
The roles of the three coordinates can be permuted.

Away from $p$ the ratio of $Q$-values has valuations divisible by $p$ by the [cyclotomic norm proof](../cyclotomic-reduction/README.md#a-norm-in-the-fixed-cyclotomic-field). The $B$-values are units there, since $\Phi_6(\zeta^i)=(1+\zeta^{3i})/(1+\zeta^i)$ is a cyclotomic unit. At $p$, put $\lambda=\zeta-1$. For the $c_Z$ cusp factors use the [small-cusp estimate](../cyclotomic-reduction/exponent-orbits.md#recovering-one-transposition). In the quotient of values at $\zeta^i,\zeta^j$ it permits replacing each factor by $T-1$ with relative error in $1+\lambda^p\mathcal O$ in the compositum, and hence in the base for the full product. For the other cluster the primitive $p$-adic polynomial has the form $U(T)=k B_0(T)+pV(T)$ with $k$ a $p$-adic unit and $B_0(T)=T^{c_X}\Phi_6(T)^b$. Both $B_0$-values are units. The values of $V/B_0$ at $\zeta^i,\zeta^j$ are congruent modulo $\lambda$. Thus the ratio of the two normalized $U$-values also belongs to $1+\lambda^p\mathcal O$.

Adjoining a $p$th root of a unit $1+\lambda^p v$ gives an unramified extension at this place. Substitute $1+\lambda z$ for the root and divide by $\lambda^p$. The resulting monic polynomial is integral and its reduction has constant nonzero derivative given by $p/\lambda^{p-1}$ modulo $\lambda$. It has a root over a finite extension of the residue field, which lifts in the corresponding unramified extension. At all other places remove the $p$th power of a uniformizer and apply the usual unit criterion for residue characteristic different from $p$. The Kummer extension is cyclic, unramified everywhere, and the cyclotomic class number is prime to $p$. This proves (1).

At a split prime 59 for $p=29$, evaluate at $T=4^i\bmod59$ for $1\le i\le28$. These arguments are nonzero and different from one, and $\Phi_6$ is nonzero throughout. At the indices where $Q$ does not vanish, all the values $Q(T)/B(T)$ lie in one pair $\{k,-k\}$ by (1), since the group of nonzero 29th powers has order two. At indices of vanishing we allow zero. Primitivity and $d<28$ ensure that at least one evaluated value is nonzero. Polynomial normalization by a scalar has no effect on this test.

## An unconditional two-prime range at regular exponents

Let $p$ be regular, let $\ell\ne3,p$ be prime, set $f=\operatorname{ord}_p(\ell)$ and $k=(\ell^f-1)/p$. Suppose the divisor of degree $d$ specializes at $p$ only to the five standard points and $(k+1)d<p-1$. Then **the entire ordered reduction at $\ell$ equals the one at $p$**, with the two conjugate cube-root points identified as a pair. No class-number assumption at the field $\mathbb Q(2^{1/p})$ is needed.

Indeed $d<(p-1)/2$ ensures (1) applies to every pair. At a place over $\ell$, the $p-1$ nonidentity $p$th roots are distinct and all $B$-values there are units. The nonzero $Q/B$ values belong to a single coset of the group of $p$th powers in $\mathbb F_{\ell^f}^\times$, of size $k$. At least one value is nonzero by primitivity and $d<p-1$. Adjoin zero to these scalars. The product of the $k+1$ polynomials $Q-aB$ has degree at most $(k+1)d$ and vanishes on the $p-1$ sample points. Hence a factor vanishes identically. Polynomial equality up to a nonzero scalar includes the multiplicity at infinity, using homogeneous degree $d$. In all three coordinate pairs this recovers the cusps with their untwisted ratios. Off the cusps the three cyclic signed ratios have to be the two roots of $\Phi_6$ and their product is $-1$; only three copies of the same root satisfy this. This also holds in characteristic two, where the roots have order three. The equal cusp counts and equal multiplicities of the standard pair now follow from the binary polynomials (and, for the pair at $\ell$, equality of the two inverse-root multiplicities). [Lean proof of polynomial recovery from the samples](../cyclotomic-reduction/ResidueRigidity.lean)

For $\ell=2p+1$ prime we have $k=2$. The [orbit computation](../cyclotomic-reduction/exponent-orbits.md) supplies the standard-reduction hypothesis for every rational torus divisor in each of the following ranges. At exponent 29 the reductions at 29 and 59 agree in degrees through nine, at 41 the reductions at 41 and 83 agree through thirteen, and at 89 the reductions at 89 and 179 agree through twenty-nine. The extra interpolation below treats larger degrees at 29.

## Removing the twists in degrees 16 and 18

Exchange $X,Y$ with $Z$ fixed. For each finite $u$ reducing to zero or one, $L_{29}(u)$ reduces to one. At 29 the coordinate sum reduces to $-1$; at 59 it reduces to $-4^k$ for some $k\bmod29$. The two numerator coordinates are the roots of $V^2-sV+s^2u$. Thus a zero gives the ordered pair of cusps with one numerator zero; a one gives a pair with the numerator ratio a primitive cube root. At a pole the two numerator coordinates have equal valuation $v(s)+v(u)/2<0$ and opposite leading terms. Indeed $v(L_{29}(u))=14v(u)$ at 59, or $1+14v(u)$ at 29 in absolute normalization. The resulting cusp $C_Z$ occurs untwisted in both conjugates. This proves that at 29 the ordered divisor is $a(C_X+C_Y)+2mC_Z+bW$.

Use (1) on the pair $X,Z$, whose missing cusp count is $c_Y=a\le9$. After removing the monomial $T^a$ and a nonzero scalar, the reduction of the pair polynomial at 59 is a monic product
$$
  f(T)=\prod_{j=1}^{a}(T-4^{k_j})
        \prod_{j=1}^{b}(T^2-4^{l_j}T+4^{2l_j}).
$$
At $4^i$ its ratio to $(T-1)^a\Phi_6(T)^b$ is zero or one of two opposite nonzero constants. At most $a$ samples vanish since the quadratics have no rational root. Multiply both polynomials by $(T-1)^{9-a-b}$ to reduce every test to $a+b=9$. Then the [interpolation certificate](ordered_59.py) finds only the monic reference itself, even among all degree-$a+2b$ polynomials with nonzero constant coefficient and the specified value constraints. Unique factorization forces every twist in the original product to be zero. The quadratic factor bound $a+b\le9$ and the interpolation are independent of the number of poles. This proves the ordered specialization claim for degrees 16 and 18.

## The three possibilities in degree 19

The [dyadic census](degree-nineteen.md) makes the reduction at two permutation invariant. The [regular-prime theorem](../cyclotomic-reduction/exponent-orbits.md) makes its reduction at 29 standard. For each ordered pair the global imaginary-part class is $Q(\zeta)/Q(\zeta^{-1})=\zeta^k\gamma^{29}$. At two all evaluations are units: a zero would require a coordinate ratio of order 29 in residue degree less than 28, whereas two has order 28 modulo 29. Permutation invariance makes the homogeneous binary norm form reciprocal up to a scalar, which is one over $\mathbb F_2$. Thus the ratio at two reduces to $\zeta^{19}$. Since $29^2\nmid2^{28}-1$, this proves $k=19\bmod29$.

At 29 we can also compute $k$ from the full primitive polynomial before removing cusps. Its reduction is proportional to $T^{c_X}(T-1)^{c_Z}\Phi_6(T)^b$. The relation $Q(T)=uT^kQ(T^{-1})$ holds modulo $(T-1)^{28}$, with scalar $u$. Divide by $(T-1)^{c_Z}$ and compare constant and first derivative at one. There are at least two digits since $c_Z\le19$. Reciprocity of $\Phi_6$ gives $k=2c_X+c_Z+2b=19+c_X-c_Y\bmod29$. Cyclically all three cusp counts therefore agree as integers. The nonnegative solutions of $3a+2b=19$ are the three stated pairs. In particular all three ordered-pair tests (1) apply.

At 59 choose as missing coordinate the one with the smallest total cusp multiplicity $z$, counting all twists. Order the other two coordinates to have cusp multiplicities $x\le y$, so $z\le x\le y$. Their ratio polynomial loses $y$ degrees at infinity and has a factor $T^x$. After removing this factor its degree is $19-x-y$, its constant is nonzero, and its evaluation weights are $T^{a-x}(T-1)^a\Phi_6(T)^b$. At most $z$ of the 28 samples vanish. The noncuspidal part cannot have degree one, since all $\mathbb F_{59}$-rational Fermat points are cusps by the 29th-power map. For each irreducible factor of the remaining polynomial let $t=-X/Y$ denote its residue root. Then $t^{29}-1=(Z/Y)^{29}$ must vanish or be a 29th power already in $\mathbb F_{59}(t)$: the extra residue degree is less than 29. Roots at which it vanishes are exactly the $z$ cusps with missing coordinate zero, counted with multiplicities.

The certificate exhausts $z,x,y$ and all polynomials passing these conditions. In each case the only answer is $z=x=y=a$ with monic polynomial $(T-1)^a\Phi_6(T)^b$. Since all three cusp counts agree, any choice of ordered pair now meets the same test. This identifies the actual points: at a cusp the ratio of its two nonzero coordinates is $-1$. Off the cusps each of the three cyclic signed ratios is a primitive sixth root, and their product is $-1$. All three must be equal, giving exactly the standard pair. Frobenius exchanges the pair, so each has multiplicity $b$.

For any coordinate pair its signed ratio $-X/Y$ generates the point field: $(Z/Y)^{29}$ lies in the ratio field, and in degree 19 a 29th root there is recovered by the norm and uniqueness argument of the [degree-16 note](closed-disks.md#recovering-the-coordinate-swap). Thus $Q$ is its primitive minimal polynomial up to sign. At a cusp with the remaining coordinate zero modulo $q=2,59$, write $v(q)=1$ and $v(z)>0$ for that coordinate relative to $Y$. The untwisted specialization gives $v(1+X/Y)=29v(z)$ by the binomial expansion, since $q\ne29$. The sum of $v(z)$ over each local orbit is a positive integer. At 29 the corresponding formula is $29v(z)-1$; the contribution from the $a$ conjugates is at least $29-a$. The locally normalized binary factors have Gauss norm one so the primitive $Q(1)$ has exactly the sum of the nonnegative local contributions. Every pair sees a cusp at all three primes, including a simple one at two. Consequently $2^{29}59^{29}29^{29-a}$ divides $Q(1)\ne0$. Since $|Q(1)|$ is at most twenty times its coefficient height, that height is at least $118^{29}29^{24}/20>10^{93}$.

## Reproduction

Run `python octic_trace.py` for both parameter degrees, followed by `python ordered_59.py`, using NumPy and python-flint. For degree $D$ the latter program takes the first $D+1$ weighted samples as interpolation coordinates. After rescaling their entries are in $\{0,1,-1\}$. The program enumerates both halves, joins them by the next three value constraints and checks all remaining values before recovering a monic polynomial. The cyclotomic lifting and identification of the ordered points are manuscript arguments awaiting independent review.
