# The two local disks at exponent 29

Let $Y_p$ be the quotient of $X^p+Y^p+Z^p=0$ by the coordinate permutations. Write $C_0,W_0$ for its cusp and cube-root orbits. Over **every quadratic extension** of $\mathbb Q_{29}$, as well as over $\mathbb Q_{29}$ itself, the entire set of local points of $Y_{29}$ is the disjoint union of two disks centered at $C_0,W_0$. Each is parametrized bijectively by the maximal ideal of the base field. For a noncentral parameter $z$, the splitting field of the ordered coordinates over the base $M$ is as follows.

| Center | Parameter in elementary symmetric coordinates | Splitting field over $M$ |
|---|---|---|
| $C_0$ | $z=s_1^2/s_2$ | $M(\sqrt{-z})$ |
| $W_0$ | $z=s_1^3/s_3$ | $M(\zeta_3,\sqrt[3]{z})$ |

In particular a sextic permutation fiber defined over $\mathbb Q$ **cannot** have an unramified cubic completion at 29. In the second disk over $\mathbb Q_{29}$ its splitting field is the unramified quadratic extension when $3\mid v_{29}(z)$, and has ramification index three and residue degree two otherwise. The first assertion uses that cubing is bijective on $\mathbb Z_{29}^{\times}$. For a degree-twelve closed point known to be a permutation fiber over a quadratic field, the same table applies at every place of that field over 29. These local conclusions are unconditional for permutation fibers. Identifying all degree-six and degree-twelve closed points as such fibers uses the separate [odd class-number hypothesis](higher-divisors.md). The two disks leave possible global points to be tested. [Earlier necessary congruences](README.md) · [Independent global rank obstruction](../sextic-points/rank29.md)

There is a sharper restriction when 29 has a single place in the degree-twelve ordered point field $L$. Its quadratic quotient field $M_0$ must ramify at 29, and $L$ then has ramification index six and residue degree two over $\mathbb Q_{29}$. Indeed away from the central fibers the three coordinates in the sum-one chart generate the splitting field of the cubic over $M_0$. A full degree-six fiber over $M_0$ therefore has Galois group $S_3$. Splitting of 29 in $M_0$ gives at least two places in $L$. If 29 is inert in $M_0$, the local quadratic base contains $\zeta_3$ and both rows of the table give extension degree at most three. For a ramified quadratic base its residue field is $\mathbb F_{29}$, so every unit is a cube. Local degree six over this base occurs only in the second row with $3\nmid v(z)$. Adjoining $\zeta_3$ then gives an unramified quadratic extension and adjoining $\sqrt[3]{z}$ gives ramification index three. Multiplication of the indices in the tower gives the assertion.

The cusp disk already puts a substantial lower bound on a rational search. Write $(1:B:C)=(d:b:c)$ with relatively prime integers and $d>0$. The [cusp valuation calculation](README.md#a-local-restriction-on-the-remaining-sextic-equation) gives $v_{29}(B)=v_{29}(C)=-n$ and $v_{29}(B-C)=13n-1$ with $n\ge1$. Primitivity forces $v_{29}(d)=n$, whence $v_{29}(b-c)=14n-1$. Also $B=C$ would factor the ordered cubic as $(T-1)(T^2+B)$, whose roots have 29th powers summing to one. Thus every rational noncentral solution in this disk has $\max(d,|b|,|c|)\ge29^{13}/2$. A search of primitive triples below that height can concentrate entirely on the cube-root disk.

The [global cuspidal descent](cuspidal-descent.md) strengthens the primitive height bound to $10^{4641}$ in the cusp disk and gives $10^{662}$ in the cube-root disk.

## A criterion at the exponent prime

Let $p\ge11$ be prime, write $M/\mathbb Q_p$ for a finite extension, and normalize $v(M^\times)=\mathbb Z$. Put $e=v(p)$ and assume $3e<p-2$. Write $s,b,c$ for elementary symmetric coordinates of weights $1,2,3$, and $N_p(s,b,c)$ for the sum of the $p$th powers of the three roots of $T^3-sT^2+bT-c$. It is the weighted equation of $Y_p$. An unordered triple up to scaling is determined by these invariants. On $s\ne0$ normalize to $(1,B,C)$, and on $bc\ne0$ one can instead normalize to $(\sigma,u,u)$ using the weight-one ratio $c/b$. Both normalizations are defined over the field of the quotient point.

On the slice $s=0$ write
$$
N_p(0,u,u)/p=\pm u^d T_p(-u)
$$
with $T_p$ monic and with nonzero constant term. This is the invariant polynomial of the distinguished line. Its coefficients in increasing order are $\binom{a+h}{a}/(a+h)$ for $2a+3h=p$, ordered by increasing $a$. Indeed the power-sum generating function is $-\log(1-sT+bT^2-cT^3)$. The constant term is $1$ if $p=6k+5$ and $k$ if $p=6k+1$, in either case a $p$-adic unit. Every other coefficient of $N_p$ besides that of $s^p$ is divisible by $p$, also by the freshman's dream. [Tzermias on the invariant polynomial](https://doi.org/10.4153/CMB-2007-030-7)

There are always the two standard disks described below. Each simple nonzero residue root of $T_p(-u)$ supplies exactly one further disk, with parameter $\sigma\in\mathfrak m_M$. All other possible disks would have to reduce to a multiple root of this polynomial. In particular, if $T_p(-u)$ has no root in the residue field, the two standard disks exhaust $Y_p(M)$.

Here is the coverage argument. At $s=1$ at least one of $B,C$ has negative valuation because $N_p(1,B,C)\equiv1\bmod p$ for integral coefficients $B,C$. Compare $-v(B)/2$ and $-v(C)/3$, using $v(0)=+\infty$. Equality puts the point in the mixed chart with $u=B^3/C^2$ a unit and $\sigma=B/C$ in the maximal ideal. The equation becomes
$$
\sigma^p/p+H(\sigma,u)=0,\qquad H(\sigma,u)=(N_p(\sigma,u,u)-\sigma^p)/p .
$$
The first term has positive valuation, so $T_p(-\bar u)=0$. At a simple root the derivative in $u$ is a unit and Hensel gives one and only one lift for each $\sigma$. This also includes the line points with $\sigma=0$. Other than $C_0,W_0$, all line points have unit $u$, since $T_p$ is monic with unit constant term.

**The cusp disk.** If $-v(B)/2>-v(C)/3$, temporarily scale to $b=1$ over an extension by a square root. Both $s$ and $c$ then have positive valuation, and $v(s)\ge1/2$ measured in the original normalization. In $(N_p-s^p)/p$ the linear terms are $(-1)^{(p-1)/2}(s-c)$, by the power-sum formula. Since $(p-1)v(s)>e$, $c$ cannot have smaller valuation than $s$. Set $z=s^2$ and $u=c/s$. These descend to $1/B$ and $C/B$ in $M$. With $g=(p-1)/2$ the normalized equation is
$$
z^g/p+H_C(z,u)=0,\qquad H_C(0,u)=(-1)^g(1-u),
$$
where $H_C$ is integral. Substitution $c=su$ and division by $ps$ gives the formula because every remaining power of $s$ is even. The derivative in $u$ is a unit. For every nonzero $z\in\mathfrak m_M$ there is a unique integral $u\equiv1$; conversely $(B,C)=(1/z,u/z)$ recovers the quotient point. Attach $z=0$ at $C_0$.

The coordinate cubic, cleared of denominators, is $zT^3-zT^2+T-u$. It has a simple bounded root by Hensel. The discriminant of the monic cubic is $-4z^{-3}$ times a unit congruent to one. That unit is a square because $p$ is odd. The two remaining roots therefore give exactly $M(\sqrt{-z})$.

**The cube-root disk.** The opposite strict inequality allows scaling to $c=1$ over an extension by a cube root. Now $s,b$ have positive valuation and $v(s)\ge1/3$. There are two cases.

- If $p=6k+5$, the lowest terms of $(N_p-s^p)/p$ with weights $1,2$ on $s,b$ are $(k+1)s^2-b$. If $v(b)<2v(s)$, its term $-b$ dominates every other term, including $s^p/p$ since $(p-2)v(s)>e$. Thus $u=b/s^2=B$ is integral. For $z=s^3=1/C$, divide by $ps^2$ after substituting $b=s^2u$. The equation is $z^{2k+1}/p+H_W(z,u)=0$ with $H_W(0,u)=k+1-u$. Hence every nonzero $z\in\mathfrak m_M$ has exactly one solution $u$.
- If $p=6k+1$, the terms of lowest order when $s$ has weight two and $b$ weight one are $s+k b^2$. If $v(s)<2v(b)$, the first term dominates, since $(p-1)v(s)>e$. Consequently $b\ne0$ and $u=s/b^2$ is integral on this branch. The invariant expressions are $z=b^3=B^3/C^2$ and $u=C/B^2$. Substituting $s=b^2u$ and dividing by $p b^2$ gives $z^{4k}u^p/p+H_W(z,u)=0$ with $H_W(0,u)=u+k$. Again there is exactly one lift. Its $u$ is a unit, giving $(B,C)=(1/(zu^2),1/(z^2u^3))$.

The indicated $H_W$ have integer coefficients because the powers after division are multiples of three and the pure $s^p$ term was removed. All terms with $1/p$ displayed here have positive valuation, including in the derivative with respect to the unknown $u$. The assumed bound on $e$ suffices. In both cases attach $z=0$ at $W_0$. Hensel's implicit function theorem gives analytic dependence on the parameter on each maximal-ideal disk.

For the splitting field, choose $\rho^3=z$. With $c=1$ the cubic has coefficients $(s,b)=(\rho,\rho^2u)$ in the first case and $(\rho^2u,\rho)$ in the second. Modulo the maximal ideal it becomes $T^3-1$, hence splits over $M(\rho,\zeta_3)$. Conversely write $x$ for any root of the cubic in the rational $s=1$ normalization. In the first case $z x^3$ is a principal unit, since it is the cube of the corresponding $c=1$ root. In the second case $z^2u^3 x^3$ is a principal unit for the same reason. Each has a cube root in $M(x)$ congruent to one. Dividing by $x$ (or by $ux$) recovers a cube root of $z$ (or of $z^2$, which also gives a cube root of $z$). In the splitting field the ratios of the three roots reduce to all cube roots of unity, so Hensel supplies $\zeta_3$ there. Thus the splitting field in both cases is exactly $M(\sqrt[3]{z},\zeta_3)$.

## Specialization at 29

The mixed equation after removing the monomial is
$$
u^4-22u^3+66u^2-30u+1.
$$
Its reduction is irreducible of degree four over $\mathbb F_{29}$. Thus the two-disk description holds whenever $e\le8$ and $4\nmid [\kappa_M:\mathbb F_{29}]$. It applies in particular to rational and quadratic base fields locally. With unramified base degree four, all four mixed roots are simple and Hensel produces four additional disks. This degree threshold is attained.

The [Lean proof](ExponentDisks.lean) certifies irreducibility of the quartic by polynomial division over $\mathbb F_{29}$. The [calculator](exponent_disks.py) checks the normalized polynomials, both weight conventions at the cube-root orbit, and lifts in the standard disks. Its finite-field calculation also verifies that the residual polynomial for the **ordered** line section has three distinct factors of degree eight modulo 29. In fact eight is the smallest degree of a local field over $\mathbb Q_{29}$ admitting an ordered Fermat point with nonstandard reduction. For degree below eight, normalize two coordinates to $(x,1)$ after permutation, put $S=x+1+y$, and use $S\equiv0$ in the residue field. In the Fermat equation all mixed terms with $S$ vanish after division by 29 and reduction, as does $S^{29}/29$ since $e<29$. Hence the reduction of $x$ solves $((x+1)^{29}-x^{29}-1)/29=0$. The cusp and cube-root residues exhaust the factors of degree below eight. Conversely a simple degree-eight residual root lifts on the line over the unramified degree-eight extension. The [cyclotomic divisibility test](cyclotomic-depth.md) gives a separate global condition on the divisor classes arising from these disks. Determining $D(29)$ still requires a global exclusion.

Run `python exponent_disks.py` here with python-flint installed. In the pinned Lean environment in `../thirteen/lean`, run `lake env lean ../../twentynine/ExponentDisks.lean`.
