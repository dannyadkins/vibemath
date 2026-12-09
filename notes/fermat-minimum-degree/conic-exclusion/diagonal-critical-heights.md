# Low-degree Fermat points on diagonal curves and their reciprocals

Let $a,b,c$ be nonzero relatively prime integers (collective gcd one), $H=\max(|a|,|b|,|c|)$, $p\ge5$ prime, and $n=p-2$. Write $M=m(aX^2+bY^2-c)$ for logarithmic Mahler measure. Intersect $aX^2+bY^2=cZ^2$ with $X^p+Y^p=Z^p$. Let $D_{\rm nt}$ be the product of absolute discriminants of the non-torsion closed point fields, once per distinct orbit.

**Manuscript theorem.** Under the supplied all-fields relative $abc$ inequality,
$$
  \liminf_{p\to\infty}\ \inf_{a,b,c}
       \frac{\log D_{\rm nt}}{p^2 M}\ \ge 1 .
$$
For every sufficiently large prime, uniformly in the rational diagonal conic, there is exactly one non-torsion orbit. Its degree is $2p$ less the explicitly described cusp and torsion multiplicities below. This argument uses one elementary critical-height average for the full diagonal family. It avoids the general moving-curve critical-height assertion. The finite-place product estimate and critical-value identities are formalized separately.

The [extension to all nonzero integer exponents](#all-diagonal-powers-and-reciprocal-curves) gives the same conclusion for $ax^e+by^e=c$ with fixed $e$, including negative exponents. In particular it treats all rational conics through the three coordinate vertices with nonzero mixed coefficients. The lower discriminant estimate continues to hold when $|e|=o(p)$.

## The average over a binomial

For each of the $n$ geometric roots $t^n=a/b$ set $s_t=(b+at^2)/c$, and, if $s_t\ne0$, put $W_t=(c/b)^2s_t^{-n}$. Write $h$ for absolute logarithmic height. Then, unconditionally,
$$
 \left|\sum_{s_t\ne0} h(W_t)-n^2 M\right|
       \le n\big(13\log(2H)+\log n\big).
$$
The $t$ are counted geometrically, including their distinct conjugates. Indeed $n$ is odd and the $at^2$ run through a full coset of $\mu_n$.

At infinity write $r=|a|\,|a/b|^{2/n}$. The normalized circle integral of $f(\theta)=\log\max(|c|,|b+r e^{i\theta}|)$ approximates the mean over the $n$ equally spaced arguments with error at most $\operatorname{Var}(f)/n$. Integrate the oscillation separately on the $n$ adjacent arcs. The function is monotone on each half circle and lies between $0$ and $\log(2H^2)$, so its variation is at most $4\log(2H)$. Replacing $r$ by $|a|$ in the integral costs at most $|\log(r/|a|)|$. Indeed by Jensen the integral is $m(rX+b-cY)$, and integrating in $X$ first gives the integral of $\max(\log r,\log|b-cY|)$. At $r=|a|$ this is $M$ by sign changes, torus substitutions, and invariance of circle measure under squaring. The error for the sum from changing radii is at most $2\log H$.

At a finite rational place write $|q|=1/q$ and use any extension to a splitting field. The uncancelled maximum for $\max(|c|,|b+at^2|)$ is $U_q=\max(|c|,|b|,|a||a/b|^{2/n})$. The product formula for heights, summed over all conjugates, lets us evaluate the full set of roots at any one extension per place. Since $\max(|c|,|a|,|b|)=1$, the sum of $|n\log U_q|$ over finite places is at most $2\sum_{q}|\log|a/b|_q|\le4\log H$. A loss from $U_q$ occurs only at $|a|=|b|>|c|$, in which case $a,b$ are units and $U_q=1$. Choose a translated root $b+z_0$ of smallest norm among $z=at^2$. For each other $z$, $|b+z|\ge|z-z_0|$. The product of these distances is $|n|$, by differentiating the monic binomial with the $z$ as roots. Hence the product of the truncated maxima is at least $|c|\,|n|$. This handles primes dividing $n$ with full multiplicities. Summed over finite places the additional loss is at most $\log|c|+\log n$. [Lean finite-place inequality](DiagonalCriticalAverage.lean)

Together these estimates give $|\sum h(s_t)-nM|\le11\log(2H)+\log n$. The projective height identity also permits $s_t=0$, whose height is zero. Finally $|h(W_t)-nh(s_t)|\le2h(c/b)\le2\log H$. This proves the displayed bound.

## Transfer to the actual point fields

In the ratio $T=X/Y$ put $R=aT^2+b$, $S=1+T^p$ and $F=c^p S^2-R^p$. The ratio reconstruction gives the original point field at every root with $RS\ne0$. At the critical ratios $bS(t)=R(t)$, and $c^p S(t)^2/R(t)^p=W_t$. The derivative of this rational function vanishes there. Equivalently
$$
 RF'-pR'F=2pc^p T S(bT^n-a).
$$
[Lean reconstruction and derivative](DiagonalConicSection.lean)

Fix a rational prime $q\nmid 6pnabc$. The critical roots reduce distinctly, and their local fields are unramified because $T^n-a/b$ has separable unit reduction. If $W_t-1$ has valuation one then $s_t$ is a unit, $F(t)$ has valuation one and $F'(t)$ vanishes modulo $q$. Here the valuation is normalized by $v(q)=1$. The coefficient of $T^p$ in $F$ is $2c^p$, so $F$ has nonzero reduction even when its leading coefficient vanishes modulo $q$.

For a Frobenius orbit of such centers of size $f$, complete over the unramified extension of degree $f$ and translate its unique critical lift $t$ to the origin. If the multiplicity of the reduced root is $k$, then $k\ge2$. Weierstrass preparation in the integers of this local field writes $F(t+T)$ as a unit power series times a distinguished polynomial of degree $k$. Its constant term has valuation one. It is Eisenstein and gives $k$ simple roots in the disk, each of ramification degree $k$ over the unramified extension. Over $\mathbb Q_q$ these disks form one orbit of degree $fk$: the residue of a root of $F$ generates the degree-$f$ residue field of the center, and Hensel lifting $T^n-a/b$ in its field recovers $t$. Distinct residue orbits therefore give distinct local primes. The different exponent is at least $k-1$. The prime contributes at least $f\log q$ to the sum of log discriminants of actual point fields. Here $R,S$ are units at the centers and hence at these roots. Cusps and torus torsion contribute nothing to this count, since their fields are cyclotomic of conductor dividing $6p$ and $q\nmid6p$. This argument has no exclusion for the leading coefficient $c^p-a^p$.

For a critical orbit let $K=\mathbb Q(t)$, $d=[K:\mathbb Q]\le n$, and $\Delta_K=\log|\mathrm{Disc}(K)|/d$. The standard generator-discriminant inequality and $nh(t)=h(a/b)$ give $\Delta_K\le\log n+2\log H$. The total normalized weight of the places where $W_t$ is a nonunit is at most $2h(c/b)+2h(s_t)\ll\log(2H)$. Here $h(s_t)\le\log(2H)+2h(t)$ by the local triangle bound. The weight over primes dividing $6pnabc$ is at most $\log(6pn|abc|)$. [Silverman, Theorem 2](https://doi.org/10.1215/S0012-7094-84-05118-4)

Apply the supplied inequality $h(W)\le A\operatorname{rad}(W)+B\Delta_K+C(1+\log d)^E$ for fixed $1<A<2$ available from the input. Ignore $W=1$, of height zero. Twice the truncated positive support of $W-1$ is bounded by its support at valuation one plus its support counted with multiplicity. The latter has weight at most $h(W-1)\le h(W)+\log2$. The preceding local argument counts the good valuation-one places with their full residue degrees. Summing over distinct critical orbits with weights $d$ yields
$$
 \log D_{\rm nt}\ge (2/A-1)n^2M
 -O_{A,B,C,E}\big(n[\log(2pH)+(1+\log n)^E]\big).
$$
The implicit constant is independent of the conic. Every coefficient is a vertex coefficient, so $M\ge\log H$ by iterated Jensen. For $H=1$, signs give $M=m(1+X+Y)>0$ by the same circle integral. Thus $M\gg\log(2H)$ uniformly. Let $p$ tend to infinity at fixed slope and then take the available slopes down to one.

## The residual orbit and its exact degree

For completeness the upper estimate uses the [monomial determinant argument](../asymptotic/fermat-asymptotic.tex) and canonical arithmetic Bézout. On a smooth conic its degree cutoff has a direct verification. For an affine closed point of degree $d$, the monomials through $j=\lfloor(d-1)/2\rfloor$ have only the relations supplied by the conic. Through $J=\lceil(d-1)/2\rceil$ their values span the residue field, since the restriction exact sequence on the geometric conic has kernel a line bundle of degree $2J-d\ge-1$ with vanishing first cohomology. Add just enough monomials of degree $J$ to span. The integral relations on this list have basis the conic multiplied by monomials of degree at most $j-2$, by Gauss's lemma. Their lattice covolume is at least $\exp(\binom{j}{2}M)$ for $j\ge2$: Gram–Schmidt in monomial order gives products of the conic with polynomials of leading coefficient one, each of coefficient norm at least $e^M$ by Jensen and Parseval. The embedding determinant and finite denominators then give, with $\eta=h([1:x:y])$,
$$
 \log|\mathrm{Disc}(\mathbb Q(x,y))|
 \le (d+O(1))d\eta-(d^2/4+O(d))M+O(d\log(2d)).
$$
The bounded small degrees are absorbed by increasing the constants. Canonical arithmetic Bézout gives $\sum d_i\eta_i\le pM+2\log3$, with multiplicities. Applying the upper inequality to the distinct non-torsion orbits, bounding the positive height term with their largest degree $d_*$, and retaining its negative square term gives
$$
 \frac{\log D_{\rm nt}}{p^2M}
 \le 1-\big(1-d_* /(2p)\big)^2+O(\log(2p)/p).
$$
There is a non-torsion orbit for large $p$ by the lower estimate. Hence $d_*/(2p)\to1$ uniformly. The [coarse whole-curve lower bound](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve) from the same supplied height input gives degree at least $\kappa p$ for every non-torsion point, for an absolute $\kappa>0$ and sufficiently large $p$. No second such orbit or extra multiplicity can fit in the remaining $o(p)$ degrees.

The complete intersection has degree $2p$. Its coordinate cusps are exactly the rational ones selected by $a=c$, $b=c$, and $a=-b$ respectively. A $p$th root of unity with rational square equals one for odd $p$. Each selected cusp contributes two by using the vanishing coordinate as local parameter; the other affine coordinate changes from its cusp value at order $p$. To list the torus torsion, if $x,y$ are roots of unity the equation $ax^2+by^2=c$ gives $x^2+x^{-2}=(c^2+a^2-b^2)/(ac)$, a rational algebraic integer in $[-2,2]$. Likewise for $y$. Their orders therefore divide $24$, and in particular are prime to $p\ge5$. The Fermat equation forces $x^p,y^p$ to be conjugate primitive sixth roots, so $x,y$ are themselves that pair. Their conic is $a=b=-c$. The ratio $t=x/y$ has order three. The derivative identity shows multiplicity two if $3\mid n$, and one otherwise: $R,S,t$ are nonzero there and $bt^n-a$ has a simple zero when it vanishes. Thus the unique non-torsion orbit has degree
$$
 2p-2\big({\bf1}_{a=c}+{\bf1}_{b=c}+{\bf1}_{a=-b}\big)
   -2{\bf1}_{a=b=-c}\big(1+{\bf1}_{3\mid p-2}\big).
$$
In particular no rational diagonal conic contains a non-torsion point of degree at most $p-2$ for sufficiently large $p$ under the input. Other conics and the finite exponents remain in the whole-curve problem.

## All diagonal powers and reciprocal curves

Let $e$ be a nonzero integer, $0<|e|<p$, and use $ax^e+by^e=c$ in the two-dimensional torus. Its geometrically irreducible plane closure has degree $k=e$ for $e>0$ and $k=2|e|$ for $e<0$. Indeed inversion in the torus identifies the negative-power curve with the smooth positive-power diagonal curve. Clearing denominators introduces no coordinate component. Put $n=p-e>0$. In particular $\gcd(n,|e|)=1$.

For any sequence of such exponents with $|e|=o(p)$ the uniform lower bound $\liminf \log D_{\rm nt}/(p^2M)\ge1$ still holds under the supplied input. Here $M=m(aX+bY-c)$ is also the Mahler measure of the primitive plane equation by the power and inversion maps on the unit torus. For **each fixed signed $e$** the intersection contains exactly one non-torsion orbit for every sufficiently large prime, uniformly in the three coefficients. For $e=1$ this includes all rational lines with three nonzero coefficients. For $e=-1$ it includes every conic $aYZ+bXZ=cXY$ with $abc\ne0$.

Here are the changes in the lower bound. Define $R=b+aT^e$, $S=1+T^p$. At the critical ratios $t^n=a/b$ one has $bS(t)=R(t)$, and $W=c^p S^e/R^p$ takes the value $(c/b)^e s_t^{-n}$ with $s_t=R(t)/c$. Differentiation gives
$$
  e S'R-p R'S=epT^{e-1}(bT^n-a).
$$
Use only points where $tRS\ne0$. These rational-function formulas hold for either sign of $e$. The values $z=at^e$ still form a full coset of $\mu_n$ and have radius $|a|\,|a/b|^{e/n}$. In the circle argument the variation is at most $2\log(2H)+(2|e|/n)\log H$. The archimedean radius replacement costs at most $|e|\log H$ in the sum, and the finite radius replacements at most $2|e|\log H$. The full finite cancellation estimate remains $\log|c|+\log n$. The height error in replacing $h(W)$ by $nh(s_t)$ is at most $|e|\log H$ per root. Consequently
$$
 \left|\sum_{s_t\ne0}h(W_t)-n^2M\right|
 \le n\left[(3+4|e|+2|e|/n)\log(2H)+\log n\right].
$$
The same bound covers the omitted zero $s_t$ by its zero projective height. The critical-field discriminant estimate is unchanged. The nonunit support now costs at most $2h(c/b)+2h(s_t)$ with $h(s_t)\le\log(2H)+|e|h(t)$ for positive $e$. For negative $e$ use the identical height estimate at $t^{-1}$.

In the local transfer omit primes dividing $6penabc$. At the remaining primes the critical roots still reduce to distinct units, and a valuation-one zero of $W-1$ forces $R,S$ to be units. For $e>1$ the coefficient of $T^p$ in the polynomial $c^pS^e-R^p$ is $ec^p$ since $e\nmid p$. For $e=1$ its coefficient of $T$ is $-pab^{p-1}$. For $e=-l<0$ use $c^pT^{lp}-(bT^l+a)^pS^l$, whose constant coefficient is $-a^p$. In each case the reduction is nonzero and at the chosen center the polynomial is a unit times $W-1$. The preceding preparation proof gives the same field-discriminant weight. Over characteristic zero $y^e=c/R$ and $y^p=1/S$ reconstruct $y$ in the ratio field, using integers $i,j$ with $ie+jp=1$ and $y=(c/R)^i(1/S)^j$. Compatibility is exactly $W=1$. This also gives the unique Fermat lift at each such ratio. The support cost of the added rational primes is at most $\log |e|$ per degree. Since $n/p\to1$ and $|e|/p\to0$, all the errors above divided by $p^2M$ tend to zero uniformly. This proves the lower bound, including growing $e$.

For the orbit conclusion fix $e$, so the plane degree $k$ is fixed. The determinant proof uses $j=\lfloor(d-1)/k\rfloor$, a spanning cutoff $J=d/k+O_k(1)$, and $\binom{j-k+2}{2}=d^2/(2k^2)+O_k(d)$ integral relations for large $d$. For the possibly singular reciprocal plane model one can check spanning directly: an orbit $D$ in the smooth torus is a Cartier divisor, and duality on the integral plane curve identifies $H^1(\mathcal O(J)(-D))^*$ with $H^0(\mathcal O(k-3-J)(D))$. The latter vanishes when $kJ>d+k(k-3)$ by its negative degree. Plane forms restrict onto the sections of $\mathcal O(J)$ by the plane hypersurface sequence. The rest of the determinant argument gives the upper bound $1-(1-d_* /(kp))^2+o_k(1)$ using $\sum d_i\eta_i\le pM+k\log3$. The lower estimate then leaves only one non-torsion orbit of multiplicity one by the coarse bound. This last deduction is for fixed $e$.

For an explicit degree let $\rho$ be a primitive sixth root and let $I$ be one if $a\rho^e+b\rho^{-e}=c$, zero otherwise. This is a rational coefficient test. If $3\mid e$ it reads $c=(-1)^{e/3}(a+b)$, and otherwise it reads $a=b$ and $c=a(\rho^e+\rho^{-e})=\pm a$ with the sign determined by $e$. Set $K=0$ for $e<0$ and, for $e>0$, set
$$
 K=e\big({\bf1}_{a=c}+{\bf1}_{b=c}+{\bf1}_{b=(-1)^{e+1}a}\big).
$$
The residual degree is exactly
$$
 kp-K-2I\big(1+{\bf1}_{a=b,\ 3\mid p-e}\big).
$$
For positive $e$ each selected coordinate cusp has multiplicity $e<p$ by the same local parameter calculation. A reciprocal curve intersects the coordinate lines only at coordinate vertices, none on the Fermat curve. For any torus torsion point the rational algebraic integer $x^e+x^{-e}$ restricts the order of $x^e$ to $1,2,3,4,6$, and similarly for $y^e$. Since $p\nmid e$ and $p\ge5$, the standard sixth-root pair is the only possibility. At its ratios $R,S$ are nonzero, and the differentiated identity gives the multiplicity as above. In particular on the distinguished line $a=b=c$, $e=1$, the formula gives $p-5$ or $p-7$. It does not test auxiliary equations with additional monomials.

The [PARI checks](check_diagonal_critical.gp) include a degree-58 field at 29 where prime 7 divides the leading coefficient: the critical center supplies weight one and the actual discriminant valuation is three. They also test finite cancellations at primes dividing $n$. From the pinned project in `../thirteen/lean`, build the local average after the conic identities.

```sh
d=../../conic-exclusion
mkdir -p .lake/build/lib/lean
for m in DiagonalConicSection DiagonalCriticalAverage; do
  lake env lean -R "$d" -o ".lake/build/lib/lean/$m.olean" "$d/$m.lean" || exit 1
done
gp -fq -s 100M "$d/check_diagonal_critical.gp"
```
