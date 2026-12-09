# Cubic Fermat points and an obstruction of period 420

**Unconditional obstruction to degree-three reduction (proof draft).** For any prime $p\ge11$, a degree-three point on $F_p:X^p+Y^p+Z^p=0$ can specialize to a closed point of degree three at two only when
$$
p\equiv1,43,71,113,211,253,281,323,337\pmod{420}.
$$
In 87 of the 96 reduced residue classes the whole reduction of every cubic orbit is supported on the three rational cusps and the standard quadratic orbit. In particular a point over a cubic field in which two is inert must then reduce to a rational cusp. A cubic point can have field inert at two and still reduce to a rational cusp with multiplicity three. Ruling out that disk uses the additional hypotheses below. The obstruction to degree-three reduction itself uses Hilbert reciprocity unconditionally.

For example, let $K$ be a cubic field inert at two, and suppose there is a non-torsion point at an exponent in those 87 classes. Permute the coordinates so it reduces to $(1:1:0)$, and write $x=X/Y,z=Z/Y$. Then $v_2(z)\ge1$ and $v_2(x+1)=p v_2(z)$. Indeed $(x^p+1)/(x+1)$ reduces to $p\equiv1$ at this cusp. In particular the ordinary absolute logarithmic height satisfies $h(x)\ge (p-1)\log 2$: the one place above two accounts for the full local degree three in $h(1/(1+x))$, and $h(1+x)\le h(x)+\log 2$.

Assume in addition that $p^2\nmid2^{p-1}-1$ and $\mathbb Q(2^{1/p})$ has odd class number. The following stronger conclusions use these hypotheses for the saturated logarithm tests.

* For $p\equiv5\pmod6$, there is no closed point of degree three unless $p\equiv71,113,281,323\pmod{420}$. Even in those four classes any cubic point has cyclic cubic residue field, two is inert in that field, and its three conjugates are exactly its three cyclic coordinate permutations.
* There are no cubic points for $p\equiv7\pmod{60}$ either. Combined with the [quadratic theorem](uniform-quadratic.md), the minimum degree of a non-torsion point is at least four in **50 of the 96 reduced residue classes modulo 420**, under the stated hypotheses. This count describes residue classes. It makes no assertion on the density of exponents satisfying the class-number hypothesis.
* More generally, at any exponent passing the quadratic rank tests, the only possible cubic residue is inert at two. The nine classes listed below are necessary for such a point. This gives a partial answer in degree three to Tzermias's question about Galois and permutation orbits. [Tzermias, Question 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83103)

## Reciprocity for the actual point, without saturation

Write $L=\mathbb Q(\lambda)$ with $\lambda^p=2$. On any one of the three projections let $(t,w)$ be the values in the cubic field $K$, so $w^2=1+4t^p$. The Kummer element $\delta=\operatorname{Norm}_{K\otimes L/L}(1+\lambda^2t)$ is nonzero. A finite branch value would have degree $p$ and cannot belong to $K$. Its norm down to $\mathbb Q$ is $\operatorname{Norm}_{K/\mathbb Q}(1+4t^p)=\operatorname{Norm}_{K/\mathbb Q}(w)^2$, since the product over the $p$ conjugates of $\lambda$ is $1+4t^p$.

At every place above an odd prime $q\ne p$, the valuation of $\delta$ is even. Work in any local factor of $K\otimes L$ before taking the norm. If $t$ has negative valuation, $2v(w)=p v(t)$ forces $v(t)$ even. If $t$ is integral and the factor $1+\lambda^2t$ is a nonunit, the other factor in $1+4t^p=(t+\lambda^{-2})B(t)$ is a unit, because the derivative at $-\lambda^{-2}$ is a unit. Thus $v(1+\lambda^2t)=2v(w)$. Taking local norms preserves evenness.

Use the positive tests $\lambda-1,1+\lambda^3$, the norm-one factor at $k=1$, the product of the norm-five factors at $k=1,3$, and the norm-25 factor at $k=5$. All have even ideal valuations, so their symbols against $\delta$ are trivial at these $q$ and at the real place. At $p$ they are units, with respective polynomial representatives $u(\lambda)\in\mathbb Z[\lambda]$. At *every* place above $p$, the residue of $\lambda$ equals $2$ because $T^p-2=(T-2)^p$ in characteristic $p$. For a place of residue degree $f$, the quadratic character of $u(2)$ there is the $f$-th power of its character in $\mathbb F_p$. The product of the local Hilbert symbols above $p$ is therefore
$$
\left(\frac{u(2)}p\right)^{\sum_{v\mid p} f_v v(\delta)}=1,
$$
by the square norm. This argument includes the Wieferich case and does not require $\mathbb Z[\lambda]$ to be maximal at $p$. Hilbert reciprocity now forces all five symbols to vanish at the unique place over two. As in the [unit calculation](uniform-quadratic.md), the two signs of a trinomial give identical bits against the deep local representatives used below. This gives the two original and three trinomial bits used in the certificate. It applies directly to the Kummer element of the point, so it needs no assertion about dividing a rational Jacobian class by two.

## A direct test on a cubic residue

The [quadratic and cubic disk proof](uniform-quadratic.md#consequences-in-degree-three) treats the thirteen other disks. The two cubic Frobenius orbits in characteristic two can be charted with $Z=1$ and $x$ one of $\alpha,1+\alpha$ where $\alpha^3+\alpha+1=0$ over $\mathbb F_2$. Indeed the six choices of $x\in\mathbb F_8\setminus\{0,1\}$ give unique $y$ since $p$ is prime to seven; the two indicated representatives have distinct Frobenius orbits. Work in the unramified cubic extension of $\mathbb Q_2$. In its ring modulo four use the same polynomial defining $\alpha$. Each residue has eight possible lifts of $x$ modulo four. Each determines $y=(-1-x^p)^{1/p}$ uniquely there. The unit group modulo four has exponent dividing fourteen. Thus the lifts only depend on $p\bmod14$.

For each of the three hyperelliptic projections form $t=-XY/Z^2$ or its cyclic permutation. Let $Q(T)=\operatorname{Norm}(1+tT)$ from the unramified cubic ring. Retain its coefficients modulo four with constant term one and lift them to integers. The local Kummer image, relative to the base divisor at infinity, is represented by $Q(\lambda^2)$. Its squareclass is unchanged by the coefficient lifts: their difference is divisible by $4\lambda^2$ and $Q(\lambda^2)$ is a unit. On reduction $t$ has order seven. In fact $t=1$ would force the two $p$th powers in unit coordinates to be inverses with sum one, hence primitive cube roots in $\mathbb F_8$. The polynomial $\bar Q$ is therefore an irreducible cubic dividing $1+T^7$.

Put $G(T)=(Q(T^2)-Q(T)^2)/2$, an integral polynomial with zero constant term. For each test unit $u$ of the [uniform descent](uniform-quadratic.md), put $D_U=TU'/U$ using its reduction $U$ in the local polynomial coordinate. The local Hilbert bit of the Kummer image is
$$
 [T^p]D_U(T)\,\frac{\bar G(T)}{\bar Q(T)^2}. \tag{1}
$$
Indeed divide the Kummer representative by $Q(\lambda)^2$ to obtain $1+2G(\lambda)/Q(\lambda)^2$. Modulo $\lambda^{2p+1}$ it is the product of $1+\lambda^{p+i}$ over the nonzero coefficients of $T^i$ for $1\le i\le p$ in $\bar G/\bar Q^2$. Cross terms and errors of lifting coefficients have valuation greater than $2p$. For $i<p$ use the local Hilbert formula with $m=p-i$. It holds also for even $m$ because squaring reduces $m$ to its odd part and the logarithmic derivative over $\mathbb F_2$ has identical coefficients at $m$ and $2m$. The latter follows by factoring into $1+T^a$ for odd $a$ up to squares. The remaining class at $i=p$ is $1+4=5$, which generates an unramified quadratic extension and pairs trivially with units. This proves (1).

For Stoll's two ordinary characters $D_U=T^k/(1+T^k)$ with $k=1,3$. For the three trinomials of index $k=1,3,5$, use the same term plus
$$
 T^h\left(\frac{h}{1+T^k}+\frac{T^k}{(1+T^k)^2}\right),\qquad h=(p+k)/2.
$$
Terms at or above $2h>p$ are unnecessary. Each fixed rational series after multiplication by $\bar G/\bar Q^2$ has denominator dividing $1+T^{210}$. Indeed $\bar Q$ is coprime to $1+T^k$ and both divide $1+T^{105}$ without multiplicity. The unshifted series has numerator degree at most its denominator degree; its positive-index coefficients are periodic with period 210. For the two shifted series the numerator degree is strictly smaller, so periodicity starts at zero. When $p$ increases by 420, $p\bmod14$, $h\bmod2$, $p\bmod210$, and $(p-h)\bmod210$ all stay fixed.

The [finite certificate](cubic_period.py) tests all eight lifts in each of the two orbits, simultaneously in every projection, for each reduced class modulo 420. The only classes where any lift has all its symbols zero are
$$
1,43,71,113,211,253,281,323,337\pmod{420}.
$$
Of these exactly four are five modulo six. None is seven modulo sixty. There are 48 reduced classes five modulo six and six more seven modulo sixty. This proves the cubic exclusions.

## Cyclicity in the four remaining classes

For each of the four classes there is exactly one admissible lift modulo four per cubic Frobenius orbit. Coordinate cycling preserves each orbit because it acts on a set of two places with order dividing three. It preserves rationality, so a rational divisor $D$ and its cycle $\sigma D$ agree modulo four in this disk.

At any subsequent first differing digit, the difference belongs to the two-dimensional subspace $\operatorname{im}(1-\sigma)$ of the cubic disk tangent space, identified with $\mathbb F_8$ over $\mathbb F_2$. Indeed $D,\sigma D,\sigma^2D$ all have the same preceding digits. Summing their successive cyclic differences gives zero in the tangent space; for an order-three action in characteristic two the kernel of $1+\sigma+\sigma^2$ is the image of $1-\sigma$. The difference also pairs trivially with the global descent characters, since $D-\sigma D$ is rational. At these depths there is no shallow square term.

All four classes have $p\equiv29\pmod{42}$. On both residues $p\equiv1\pmod7$ gives $y=1+x$ and $y'=1$. The $A_3$ character sums the constant coefficients at $i\equiv1\pmod3$. For a fixed denominator these are the coefficients of $x^{w_X-1}y^{w_Y-p}$, where $w_k=p-2i$ at that denominator and $w_j=i$ at the others. Increasing $p$ by 42 does not change existing coefficients. It adds seven indices in the congruence class, a geometric progression whose ratio is a nontrivial seventh root: the ratios for successive indices separated by three are $(xy)^3,(y/x^2)^3,(x/y^2)^3$ in the three charts. Each has order seven, by the preceding order argument. Their sum is zero. The resulting three tangent rows are consequently the same as at $p=29$.

For completeness the certificate computes the cycle action on tangent digits. Send $(x,y,1)$ to $(y/x,1/x,1)$, identify the image with the original residue by inverse Frobenius, and differentiate the first coordinate. If the image corresponds to $2^j$-power Frobenius, the action on $v$ is $((x+y)v/x^2)^{2^{3-j}}$. The $A_3$ rows pair with these digits by the field trace. The matrix on the image of $1-\sigma$ has rank two on each orbit. Therefore no first differing digit exists, and $D=\sigma D$ by completeness. A size-three closed orbit is cycled freely: the only projective fixed points on this Fermat curve are the standard cube-root points. Galois acts transitively on its three geometric points and commutes with the three-cycle. Its permutation image is the cyclic group of order three, proving the field and orbit claims.

Run `python cubic_period.py` with the [sieve dependencies](../nineteen/). The independent check `python cubic_characters.py --through 113 --audit-offsets-through 113` compares each of the fifteen symbol bits at each of sixteen cubic lifts with the original unramified-ring norm and squareclass calculation. The periodicity and the descent to rational divisors are manuscript proofs.
