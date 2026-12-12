# A proposed seventh equation from fourth descent

**Research draft, under audit.** We use two dilogarithms to compute a missing coefficient of the logarithm test. This argument is a proposed extension of the [six equations](six.md). Neither the descent comparison nor its use in the Fermat problem has had independent verification.

## Statement and conventions

Let $p\ge47$ be regular, $P=p-1=2g$, $K=\mathbb Q(\zeta)$, $F=\mathbb Q_p(\zeta)$ and $E=F^+$ the fixed field of $\zeta\mapsto\zeta^{-1}$. Use the same $\pi$ as in the [first calculation](README.md), with $\pi/(\zeta-1)$ reducing to one and $\pi^P=-p$. Write $v(\pi)=1$. Use additive notation for power classes. Indices of characters of $\Delta$ denote powers of the Teichmüller character. At an index $0<i<P$ the log coefficient of a local unit means the coefficient of $\pi^i$ in that eigenspace, reduced modulo $p$. At the odd indices used here ($i>1$) it is defined on power classes.

Use one wild quotient passing the reference checks of [the sixth equation](six.md). Keep the notation $D,A,R$ there, indexed from $-1$. The common slope is $s=A_5=D_3$. Write $C_2,C_4,C_6$ for the three constants constructed below, distinct from the differential normalizations of the first calculation. Our proposed equation is
$$
 R_9-sR_8=\big(A_7-sA_6+u(C_6-C_4)\big) R_6,\qquad
 u(C_4-C_2)=A_7-sA_6-D_5+sD_4. \tag{9}
$$
The second equality suffices to determine $u$ when $C_4\ne C_2$. There is also a separate check from Frobenius. This equation applies before any permutation argument in characteristic zero. In particular it may be evaluated on the same [nonstandard orbit vectors](residue-test.md).

## A comparison on the real local field

For $k=2,4,6$ put $m=P-k-2$. We need a functional on the kernel of
$$
 \partial:[x]\longmapsto x\wedge(1-x)
$$
in the pre-Bloch group of $E$ modulo $p$, with target the exterior square of $E^\times/E^{\times p}$. All symbols have $x\ne0,1$. Impose the five-term relation. We use only character $m$.

**Dimension bound.** This part of the kernel has dimension at most one. Here are the standard inputs to this bound. The kernel modulo $p$ fits into an exact sequence from $B(E)/p$ to that kernel and then to $K_2(E)[p]$. More explicitly, if the integral boundary of a lift is $p w$, send it to the class of $w$ in $K_2(E)$ localized at $p$. Changing the lift by a multiple of $p$ changes $w$ by a boundary. This is well-defined since the exterior square has no $p$-torsion ($E^\times$ has none after localization, hence is a filtered union of free submodules). Its kernel comes from the integral Bloch group. This uses Matsumoto's presentation, with the difference between the antisymmetric square and the exterior square immaterial at odd $p$. [Suslin's exact sequence](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=495) gives a surjection $K_3^{\rm ind}(E)/p\to B(E)/p$. The weight-two motivic coefficient sequence and the [norm-residue comparison](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=491) give
$$
 0\to K_3^{\rm ind}(E)/p\to H^1(E,\mu_p^{\otimes2})
 \to K_2(E)[p]\to0.
$$
Thus the required dimension is at most the dimension of character $m$ in the middle term. Restrict to $F$ by the quadratic extension. Kummer theory identifies that eigenspace with character $m-1$ on $F^\times/F^{\times p}$, tensored with $\mu_p$. It is a single line by the unit filtration. These uses of $K$-theory are only dimension bounds. No scalar in a comparison between a Chern class and a regulator will be needed.

**The cyclic function.** Choose $\tau\in G_F$ whose Kummer character on $F^\times$ is the log coefficient at $m-1$, using $\zeta$ to identify $\mu_p$ with $\mathbb F_p$ and taking zero on the uniformizer. It fixes all $p$th roots of elements of $E$. Put
$$
 d(z)=\prod_{i=1}^{p-1}(1-\zeta^i z)^i,\qquad
 r_\tau[x]=\log_\zeta\frac{\tau\sqrt[p]{d(\sqrt[p]x)}}{\sqrt[p]{d(\sqrt[p]x)}} .
$$
Changing the lift by a multiple of $p$ changes $w$ by a boundary. This is well-defined since $d(\zeta z)/d(z)=(1-z)^p/(1-z^p)$. It kills the five-term relation by the cyclic dilogarithm identity in [Calegari, Garoufalidis and Zagier, `2.5](https://www.math.uchicago.edu/~fcale/papers/Nahm.pdf#page=15). The identity there is an algebraic identity in the field obtained by adjoining $\zeta$ and $p$th roots of elements of the base field. The choice of field here ensures that $\tau$ fixes this field. We may project the functional onto character $m$. In fact evaluating on the projected symbol amounts to using the projected Kummer functional in the radical extension, as conjugating $\zeta$ to $\zeta^a$ changes $d$ modulo powers by the scalar $a^{-1}$.

**The analytic function.** Take the [Coleman dilogarithm](https://arxiv.org/abs/2007.11014) with branch $\log p=0$, so $\log\pi=0$, and use the five-term function
$$
 \mathcal D(x)=\operatorname{Li}_2(x)+\tfrac12\log x\log(1-x),\qquad
 d\mathcal D=\tfrac12(\log x\,d\log(1-x)-\log(1-x)\,d\log x).
$$
For even $0<i<P$ let $l_i(x)\in\mathbb Z_p$ be the exact coefficient of $\pi^i$ in $\log x$. Write $[m]$ for extraction of the exact coefficient at $m$. Define the alternating bilinear form
$$
 W_m(x,y)=\frac{v(y)l_m(x)-v(x)l_m(y)}m+
 \sum_{i+j=m,\ i,j>0\ {\rm even}}\frac{j-i}{2m}l_i(x)l_j(y) .
$$
Set
$$
 \mathcal R_m[x]=\big([m]\mathcal D(x)-W_m(x,1-x)\big)/p\bmod p .
$$
This is integral before reduction. To see this, use $T=\pi^2$ and lift units to integral power series in $T$ with constant a rational $p$-adic unit. If $x,1-x$ are units, integrate the differential above at the constant argument. In degree $j=m/2$ the two constant logarithms are zero modulo $p$. The coefficient is the sum in $W_m$. Higher powers contributing to that character have degrees $j+bg$. The first such degree $j+g$ is below $p$ and contributes a multiple of $p$. For $j+2g<2p$ the differentiation and integration lose at most one factor of $p$ since the outer index is prime to $p$. For $b\ge3$ the losses are at most twice $\lfloor\log_p(j+bg)\rfloor<b$. For $v(x)>0$ write $x=T^{v(x)/2}u(T)$ and use the series for $\operatorname{Li}_2(x)$ directly. The logarithmic derivative of the power of $T$ in this series gives the extra term $-v(x)l_m(1-x)/m$. At indices $j+bg$ with $b=1,2$, possible denominators from $\operatorname{Li}_2$ can also be checked by differentiating the series first, losing at most one at $b=2$. The other cases follow by reflection and inversion. Thus the quotient is integral. The five-term relation follows from the one for $\mathcal D$ and bilinearity of $W_m$ on the boundary. The functional has character $m$.

**Fixing the normalization.** Use $x=\pi^{m+P}$. The boundary vanishes modulo $p$ since $1-x$ has a $p$th root $a=1+\pi^m+\cdots$ in $E$. The series give $[m]\mathcal D(x)=-p$ and $l_m(1-x)=p$ modulo $p^2$, so $\mathcal R_m[x]=P/m=-1/m\bmod p$. On the other hand $d(1)$ is a $p$th power modulo the irrelevant sign by pairing $i,p-i$ (the root-of-unity exponent vanishes by summing squares). In $\log(d(a)/d(1))$ the leading coefficient at $\pi^{m-1}$ is $-1$, since
$$
 \pi\sum_{i=1}^{p-1}\frac{-i\zeta^i}{1-\zeta^i}\equiv p-1\bmod\pi .
$$
Reflection gives $r_\tau[x]=1$. The same computation on $\sigma_b x$ multiplies both answers by $b^m$, so projection does not change them on this example. By the dimension bound, **on the kernel in character $m$** we have
$$
 r_\tau=-m\mathcal R_m . \tag{10}
$$
This is a comparison on differences with equal exterior products. It does not identify the two functions on all symbols.

## The global comparison

Normalize $T_i$ in the $i$th kernel for $1\le i\le4$ by $\pi^* T_i=T_{i-1}$ for $i>1$ using the Rosati involution and $T_1=\operatorname{div}(1-t)/p$ as a divisor class. Thus $\pi^*=-\pi$. Use a complement to $\operatorname{Gal}(K(T_4)/K)$ in the group over $\mathbb Q$ and take $T_i$ of character $1-i$ for it. Such a complement exists since the extension over $K$ is cyclic of order $p$ and $|\Delta|$ is prime to $p$. The [torsion description](README.md#the-depth-obstruction) shows that $T_3$ is rational over $K$. Define the power class $U$ over $K$ by
$$
 \sigma T_4-T_4=\chi_U(\sigma) T_1,\qquad
 \sigma\sqrt[p]{U}/\sqrt[p]{U}=\zeta^{\chi_U(\sigma)} .
$$
It has character $-2$ and is a unit class by good reduction outside $p$, its character at $p$, and regularity. Its localization is nonzero, so the coefficient $u$ of $\pi^{P-2}$ in its local log is nonzero. Locally choose the representative $U=\exp(u_0\pi^{P-2})\in E$ where $u_0$ lifts $u$. This is possible by projecting the real local unit and using the logarithm on $1+\pi^2\mathcal O_F$. Write $L=F(\alpha)$, $\alpha^p=U$, and choose $b\in\operatorname{Gal}(L/F)$ with $b\alpha=\zeta\alpha$. Then $bT_4=T_4+T_1$.

For a global class $y$ of character $-k$ put $A_y=\kappa_1(y)$ with log coefficient $\delta$ at $P-k$. Define $\kappa_i$ as in [the two-step test](six.md#a-two-step-descent-on-small-disks) by functions of divisor $pT_i$, over $K(T_4)$ for $i=4$. In particular
$$
 b\kappa_4(y)-\kappa_4(y)= A_y,\qquad
 \kappa_4(\pi^a y)=\kappa_{4-a}(y)\quad(0\le a\le3).
$$
All functions are evaluated on degree-zero divisors. This removes the ambiguity of constant factors. These formulas follow by pullback of functions, as for $\kappa_2$. All power classes here are virtual units outside $p$ by good reduction. The character of $A_y$ makes it a global real unit class by regularity. At $k=2$ we will use $y$ in the torsion line. The fourth evaluation has character $-k-3=m-1$ over the complement.

Suppose $\Xi$ is a sum of symbols in real global units $x,1-x$, projected to character $m$, with
$$
 \partial\Xi=U\wedge A_y
$$
in the exterior square of global units modulo powers. Then, restricted to the field $H$ adjoining all $p$th roots of real global units to $K$,
$$
 \kappa_4(y)+d(\Xi)=0 \quad\text{in } H^\times/H^{\times p} . \tag{11}
$$
Here $d([x])$ denotes the class of $d(\sqrt[p]x)$. For clarity, we give the central extension argument for this step.

* For $B$ representing $\kappa_4(y)$ in $K(T_4)$ we have $bB/B=A_y w^p$. For two lifts of elements $\sigma,\gamma$ of $\operatorname{Gal}(H/K)$, the action of their commutator $\sigma\gamma(\gamma\sigma)^{-1}$ on $\sqrt[p]B$ has exponent $-(\chi_U\wedge\chi_{A_y})(\sigma,\gamma)$. Indeed for a lift of $b$ one uses $w\sqrt[p]{A_y}$ as multiplier up to a root of unity. For a lift fixing $K(T_4)$ the multiplier is constant in $\mu_p$. This proves the formula by bilinearity, since the extension over $H$ is central.
* For $d(\sqrt[p]x)$ the corresponding exponent is $+(\chi_x\wedge\chi_{1-x})(\sigma,\gamma)$ by the transformation formula for $d$. Explicitly the multiplier when the root is multiplied by $\zeta$ is $(1-\sqrt[p]x)/\sqrt[p]{1-x}$. These computations also show that each line over $H$ is invariant. Under $\Delta$, the class of $d([x])$ changes as the symbol with one inverse cyclotomic twist, by reindexing the product.
* For the product in (11) the commutators cancel, giving an abelian extension over $K$. It is unramified away from $p$ since $1-\zeta^i\sqrt[p]x$ is a unit there (the product over all $i$ is $1-x$). If nontrivial over $H$, the extra Galois line has character $2-m$, even, whereas every character of $\operatorname{Gal}(H/K)$ is odd. The plus part under complex conjugation would therefore give a cyclic degree-$p$ extension of $K$ with Kummer character $m-1$, unramified away from $p$. There is no such extension. By regularity only the character one can occur in the odd part of global $p$-units modulo powers. This proves (11).

The projection on $d(\Xi)$ can be interpreted either by a projected sum of symbols or by a projected functional. In the local field obtained by adjoining all $p$th roots of elements of $E$ to $F$, the functional of $\tau$ on power classes may be projected to character $m-1$ using a complement to the radical Galois group. Its restriction to $F$ is unchanged. It still comes from a Galois element by Kummer duality. Choose the complement so its restriction to $L$ is the fixed one (complements are conjugate). Thus the functional, denoted $\lambda$ on $L$, vanishes on every other character. The restriction of (11) gives $\lambda(\kappa_4(y))=-r_\tau(\Xi)$ with this choice.

## A local correction on the disk

For $H_0=1+h$ with $v(h)\ge g+1$ set
$$
 c=(1+(1-U)h)^{1/p},\quad
 v_0=\frac{c-\alpha}{1-\alpha},\quad
 B(h)=\frac{d(\alpha/c)}{d(\alpha)} .
$$
Choose $c$ close to one by the exponential, with $v(c-1)\ge g-1$. These formulas also work on the analytic disk and over an unramified extension of $F$. We have
$$
 N_{L/F} v_0=H_0,\qquad b B(h)/B(h)=v_0^p/H_0 .
$$
On the graph of [the local construction](README.md#local-classes-with-prescribed-leading-logarithms) use $H_0=(1-t(Y))/(1-t(0))$. It satisfies the valuation bound on the whole closed disk. Normalize $f_4$ by its value at zero, moving the representative to avoid zero and all evaluated points. The product of this normalized function with $B(h)$ is a function over the unramified base $F'$ modulo a $p$th power on the disk. Indeed its $b$-ratio is a $p$th power by the divisor relation, with a root having value one at zero. The norm of that root is one by telescoping and evaluation at zero. Hilbert 90 in the meromorphic function field removes it. The descended function has all zero and pole orders divisible by $p$. As in the [second descent](six.md#a-two-step-descent-on-small-disks), remove monic polynomial powers to obtain a normalized analytic unit. The quotient by this unit is a constant times a meromorphic $p$th power upstairs, harmless in endpoint ratios.

To track the correction under trace and projection, we need only the small endpoints with $v(h)\ge P-9$. At such endpoints, modulo $\pi^{P+2}$ in the logarithm,
$$
 \log B(h)\equiv c_0\log(1+h),\qquad
 c_0=\frac{1-U}{p}\sum_{i=1}^{p-1}\frac{i}{1-\zeta^i\alpha}.
$$
Indeed $v(1-\zeta^i\alpha)=1-3/p$ by the $p$th power equation. Hence $v(c_0)>-3$, and $v(c-1)\ge v(h)-2$. The terms quadratic or higher in the log expansion have valuation at least $2(P-12)>P+1$, with the same bound after allowing denominators by $Pv_p(n)\le n-1$ for $n\ge3$. Replacing $c-1$ by $(1-U)h/p$ and $h$ by the log costs at least this much as well. The extra factor $c^{-\sum i}$ is a $p$th power whose log vanishes to this precision. Log errors of valuation $>P+1$ here are $p$th powers by the exponential. In particular unramified norm and endpoint subtraction become linear.

Project the normed log of $H_0$ into its characters over $F$. For an individual component $z$ of character $a$ and valuation at least $P-9$ the expression $c_0 z$ contributes to $\lambda$ only if $a=-k$. Here is the descent estimate verifying this. Directly by reindexing,
$$
 (b-1)c_0=-1+(1-U)/(1-\alpha).
$$
The last term has valuation $>P-3$. Since $\sigma b\sigma^{-1}=b^{\chi(\sigma)^3}$, for $w$ the projection of $c_0 z$ to character $m-1$, the difference $(b-1)w$ vanishes through valuation $P+2$ unless $a-3=m-1$. To see this, telescope powers of $b$ in each term of the projection. The coefficient of $-z$ is the projection multiplier for $a-3$ modulo $p$, and the errors have valuation at least $(P-9)+(P-3)$. In the vanishing case $w$ is congruent modulo valuation $>P+1$ to an element of $F$. In fact choose $t=(1-\alpha)^l/\pi^{\lfloor l(1-3/p)\rfloor}$ of valuation $1/p$ by choosing $1\le l<p$ with $-3l\equiv1\bmod p$. Then $v(bt/t-1)=3/p$. In the basis $1,t,\ldots,t^{p-1}$ the nonconstant terms have distinct valuations modulo one and gain exactly $3/p$ under $b-1$. This proves the assertion. That element of $F$ has valuation $>P-12$ and in fact $>m-1$ when the endpoints have $v(h)\ge P-k$ as below. Hence it contributes zero. For the endpoint of index $k$ we may consequently take
$$
 H_0=\exp(\delta_0\pi^{P-k})
$$
in evaluating the correction, where $\delta_0$ lifts the leading digit of the traced first evaluation. Changing this lift has no effect.

## From the two comparisons to a slope

For this last choice of $H_0$, put $\Sigma=[U/c^p]-[U]$ over $E$. Then
$$
 \partial\Sigma=U\wedge H_0,\qquad
 r_\tau(\Sigma)=\lambda(B(h)).
$$
It has the same boundary modulo powers as the localization of $\Xi$ when $\delta_0\bmod p=\delta$. For character $m$ one can project both symbols first. Compute
$$
 \mathcal R_m(\Sigma)=u\delta\left(\frac{P-2}{m}-\frac12\right).
$$
Indeed $\log c$ has first term $u_0\delta_0\pi^m$. In the two arguments $x=U$ and $U/c^p$, $\log x$ changes by $-p\log c$ and $\log(1-x)$ changes by $\log H_0-p\log c$. The latter has leading term $\delta_0\pi^{P-k}$. Using the differential for $\mathcal D$, the change through valuation $m+P$ is $\tfrac12 u_0\delta_0\pi^{m+P}$. More explicitly one can put $h'=zh$ for the integration variable $z$, so $1-x$ changes by the factor $(1+zh)/(1+z(1-U)h)$. The term with $d\log x$ has strictly higher valuation because $\log(1-U)$ has positive valuation. Terms of order $n\ge2$ gain at least $(n-1)(P-k)$ before division by $n$. The change in $W_m$ modulo $p^2$ is $-(P-2)p u_0\delta_0/m$ since the valuation of $1-x$ is $P-2$ and the only low coefficient of $\log x$ that can change modulo $p^2$ is at $m$.

Let $V_i$ be the normalized real unit class of character $-i$ with coefficient one at $P-i$. For the finite tests, the real unit matrix verifies the existence of these generators and injectivity of their localization. For $k=4,6$ compute $b_k=\mathcal R_m(\Xi_k)$ on a global symbol combination of boundary $V_2\wedge V_k$ projected to character $m$. Put $b_2=0$, using the empty combination. Take $\Xi=u\delta\,\Xi_k$ above. Equations (10) and (11) imply
$$
 \lambda(\kappa_4(y))+\lambda(B(h))=u\delta C_k,\qquad
 C_k=\frac m2-(P-2)+m b_k. \tag{12}
$$
In particular $C_2=1/2$ modulo $p$. The comparison uses the kernel of the boundary only after subtracting the global and local combinations.

For the endpoint classes $Y_j$ use the antisymmetric choices in [the two-step argument](six.md#a-two-step-descent-on-small-disks) for every $2\le j\le9$. For $k=2,4,6$, consider the four terms
$$
 Y_k,\quad \pi Y_{k+1},\quad \pi^2 Y_{k+2},\quad \pi^3 Y_{k+3}.
$$
Only the first has a first evaluation possibly requiring the correction. On this term use the descended analytic unit above. On the others the fourth evaluation is respectively $\kappa_3,\kappa_2,\kappa_1$, over the base field already. All four are now evaluated by the same endpoint calculation as in the second descent. The resulting four coefficients $a_0,a_1,a_2,a_3$ are independent of $k$. For term $i$, projecting the input to character $-k-i$ selects the output at $m-1=P-k-3$ since $T_{4-i}$ has character $i-3$. The linear term after division by $\pi^{P-k-3}$ uses the trace of the derivative at zero times the same endpoint unit, at character $g+i-2$, because the endpoint exponent is $g-k-i-1$. Cubic and higher odd powers have strictly higher valuation by $3(g-k-3)>P-k-3$ and $P v_p(n)\le n-1$ for $n\ge p$. The last coefficient $a_3$ is exactly the common nonzero leading digit of $\kappa_1(Y_j)$. The descended analytic unit is used before projecting the first term. The descent estimate shows that its correction after projection is precisely the one used in (12).

We apply this to the digit vectors $D,A,R$ with depths $k=2,4,6$ respectively. As in the six equations, the vectors give the four coefficients of a divided class modulo $\pi^4$ up to the same nonzero factor in each coordinate. Earlier vanishing coordinates gain a full $P$ in depth except the original index $-1$, which still has depth at least $P-1$ before division. The local direction subtracted in forming $A,R$ has depth at least $g-1$. For $A,R$ use the global divisions of the pair and adjusted rational class as in that argument. At $k=2$ the class represented by
$$
 Y_2+D_3\pi Y_3+D_4\pi^2Y_4+D_5\pi^3Y_5
$$
vanishes modulo $\pi^4$ in the **free** quotient by the depth of $D$. Consequently in the full module it agrees modulo $\pi^4$ with a torsion class in character $-2$. This is global since the local torsion is global. Thus (12) applies at depth two as well. The fourth evaluation vanishes on $\pi^4 M$.

For each of the three vectors $z$ we have $z_{k+1}=s z_k$ and $\delta$ is $a_3 z_k$ up to the same common factor used on the four terms. Moreover $a_2=-sa_3$ by the two-step calculation. Dividing by $a_3$ gives
$$
 z_{k+3}-s z_{k+2}=(u C_k-c_*)z_k,\qquad
 c_*=(a_0+s a_1)/a_3 .
$$
Subtracting with $D_2=A_4=1$ gives (9), including the case $R_6=0$.

## Computing the analytic function

Let $T=\pi^2$ and $Z=\zeta+\zeta^{-1}-2$. For the monic polynomial of $Z$ write $Z^g+pE(Z)=0$, obtained from $1+\sum_{a=1}^g(\zeta^a+\zeta^{-a})$. Then $Z=T U(T)$ with $U(0)=1$ and $U(T)^g=E(T U(T))$, by simple-root lifting and the choice of $\pi$. Over this power series ring take
$$
 x=\frac{\zeta^a+\zeta^{-a}-2}{\zeta+\zeta^{-1}-2},\qquad y=1-x,\qquad 2\le a\le g .
$$
Both are real global units by factoring into differences of roots of unity. Their series have constant coefficients $a^2,1-a^2$. Let $L_i,M_i$ for $1\le i<p$ be the formal log coefficients modulo $p$ of $x,y$, computed by the derivative. Use $L_0,M_0$ for the logs of the constant terms **divided by $p$**, modulo $p$. The entries $1,\ldots,g-1$ give the ordinary even local log coefficients in characters $2,\ldots,P-2$.

For $j=m/2,\ t=g+j$, write $[a,b]=L_aM_b-L_bM_a$. The formula used for $\mathcal R_m$ is
$$
 \frac{[0,j]}2+\frac{[1,j-1]}j
 -\sum_{a=1}^{t-1}\frac{t-2a}{2t} L_a M_{t-a}
 +\sum_{a=1}^{j-1}\frac{j-2a}{2j}
 (L_{a+g} M_{j-a}+L_a M_{j+g-a}) . \tag{13}
$$
Indeed the terms of degree $j$ cancel against $W_m$ except for the constant logs. The degree $t$ terms carry $T^g=-p$ and the corrections to $W_m$ give the last sum. At degree $j+2g$ one more term survives because the coefficient at index $p$ in either formal log has denominator $p$. Its numerator reduces to the coefficient at index one by Frobenius, using the log series about the constant. This contributes $[1,j-1]/2$ to the analytic part and $-(j-2)[1,j-1]/(2j)$ from the correction to $W_m$. For degree $j+bg$ with $b\ge3$ the bound on denominators gives valuation at least two after the $(-p)^b$ factor. Here $j+3g<2p$, and for larger $b$ one has $b-2\lfloor\log_p(j+bg)\rfloor\ge2$. The same estimates apply to the individual log coefficients in $W_m$.

## Checks and numerical results

In [the program](ninth.py) the matrix of rows $(L_i)_{1\le i<g}$ is invertible. Since the real global unit rank is $g-1$, this checks both the choice of generators and the injectivity needed to certify exterior products. For $k=4,6$ the exterior columns are $[a,b]$ with $1\le a<b<g$ and $a+b\equiv j\bmod g$. The last column is the pair $(g-k/2,g-1)$, the reverse of the desired orientation. Row reduction must give its coordinate vector. Carry along (13) as an extra column and negate the corresponding entry to get $b_k$. Appending this column must not increase rank. This last check compares all possible representations by the chosen symbols.

All rows below have $C_4\ne C_2$, so the torsion comparison determines $u$. For a cross-check use two split primes $q$ with a nonvanishing power digit on $V_2$. Fix a primitive $p$th root in $\mathbb F_q$, and write $l(x)$ for the discrete log after raising to $(q-1)/p$. Compare $u\,l(V_2)$ with
$$
 \frac16\sum_{t\in\mathbb F_q\setminus\{0,1\}}\big(l(t)+r\,l(1-t)\big)^3 .
$$
This is the negative cubic coefficient in the Jacobi sum $-\sum_t\zeta^{l(t)+r l(1-t)}$ for Frobenius on the quotient. Indeed the first and second moments vanish in the computation and $\pi^3 T_4=-T_1$. The value of $l(V_2)$ uses the inverse real unit matrix. The two checks agree with the value from (9). The Frobenius calculation is independently dispensable here.

### Finite results

Use (9) and the sixth row on each [nonstandard block](residue-test.md). The table gives the proposed minimum, quotient parameter, scale $u$, both regulator constants $C_4,C_6$, and the coefficient of $R_6$ in (9). For each row the line with its actual multiplicities passes both congruences. There is no nonempty smaller collection of blocks, even allowing repetitions. As before, the three-row standard-disk matrix and all the large-cusp ranks must pass separately. Under the arguments above this proves the proposed minimum by the matching line upper bound.

| $p$ | $D(p)$ | $r$ | $u$ | $C_4$ | $C_6$ | Coefficient |
|---:|---:|---:|---:|---:|---:|---:|
| 61 | 54 | 2 | 46 | 48 | 26 | 14 |
| 79 | 72 | 2 | 35 | 30 | 43 | 9 |
| 97 | 90 | 2 | 94 | 25 | 56 | 40 |
| 109 | 102 | 2 | 100 | 74 | 41 | 16 |
| 113 | 108 | 2 | 109 | 95 | 37 | 79 |
| 151 | 144 | 2 | 78 | 145 | 96 | 12 |
| 179 | 174 | 3 | 107 | 59 | 82 | 16 |
| 191 | 186 | 2 | 93 | 163 | 78 | 95 |
| 223 | 216 | 2 | 86 | 137 | 109 | 57 |
| 227 | 222 | 2 | 41 | 37 | 50 | 30 |
| 229 | 222 | 2 | 62 | 73 | 133 | 11 |
| 269 | 264 | 2 | 196 | 102 | 30 | 73 |
| 281 | 276 | 2 | 39 | 194 | 26 | 117 |
| 359 | 354 | 2 | 93 | 260 | 155 | 278 |
| 367 | 360 | 2 | 287 | 210 | 43 | 319 |
| 373 | 366 | 2 | 316 | 120 | 87 | 292 |
| 431 | 426 | 2 | 344 | 268 | 191 | 322 |
| 439 | 432 | 2 | 264 | 373 | 336 | 407 |
| 443 | 438 | 2 | 222 | 169 | 294 | 297 |
| 449 | 444 | 2 | 180 | 370 | 430 | 25 |
| 479 | 474 | 2 | 310 | 311 | 406 | 375 |
| 499 | 492 | 2 | 438 | 366 | 215 | 467 |
| 521 | 516 | 2 | 510 | 332 | 485 | 57 |
| 563 | 558 | 2 | 512 | 500 | 4 | 121 |
| 571 | 564 | 2 | 252 | 403 | 10 | 342 |
| 599 | 594 | 2 | 404 | 103 | 360 | 537 |

For instance at 79 the costs in units of six degrees are $1,1,2,7$ and the two rows are $(24,30,4,76)$ and $(61,73,18,24)$. The first allows $(0,5,2,0)$ and $(5,1,2,0)$ below degree 72. The second excludes both. The line uses $(2,1,1,1)$, with the first block repeated. At 61 the calculation gives the same proposed minimum as the separate [search at 13](sixty-one.md).

The numbers of nonzero surviving multiplicity patterns below the line degree in the other cases of this survey are

| $p$ | 193 | 331 | 349 | 397 | 419 | 457 | 487 | 509 | 601 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Patterns | 1 | 4 | 2 | 1 | 1 | 10 | 1 | 278 | 15 |

At 193 the pattern is $(2,11,13,1,0)$ in the order of [the block calculation](certificate.py). A surviving pattern is only a necessary local condition. This calculation provides no point realizing it.

### Reproduction and limits

Run `python ninth.py` with python-flint and a C++17 compiler. The script reconstructs the two weight rows and checks the Lean statements against them. It also checks the ordinary ranks and interval drops using [the same C++ program](fast_rank.cpp) as for the single congruence. From `notes/uniform-fermat/lean` run

```sh
lake env lean ../../fermat-minimum-degree/exponent-logarithms/Ninth.lean
lake env lean ../../fermat-minimum-degree/exponent-logarithms/NinthCertificates.lean
```

[Ninth.lean](Ninth.lean) checks the scalar calibration, elimination and endpoint inequality. [NinthCertificates.lean](NinthCertificates.lean) checks all 26 numerical degree implications by kernel reduction. Each block triple gives its size divided by six followed by the two residues. The proof recovers the first two multiplicities by two inverse rows modulo $p$. They are below $p$ under the degree bound. It enumerates the remaining counts recursively with the remaining budget. The finite-field derivation of the weights, the matrix checks and the analytic, cohomological and geometric arguments remain outside Lean. The extensions of the local and global descent to the fourth kernel in particular need independent review.
