# Critical values in quadratic extensions and the largest orbit

There are two refinements of the conditional minimum-degree argument. The first takes account of the parity of the critical value's valuation. The second improves the bound on the largest orbit obtained from a discriminant lower bound. The threshold $2^{2^{327690}}$ in the [explicit proof](critical-cutoff.md) still uses the two advertised all-fields inequalities.

## A relative height hypothesis at degree at most two

Let $\Delta_K=\log|\operatorname{Disc}K|/[K:\mathbb Q]$ and let $\lambda_K(S)$ be the normalized sum of log residue norms at a finite set of places. Consider $L/K$ of degree at most two and $z,1-z$ units away from $S$ upstairs, where $S$ is a set of places of $K$. Suppose, for a fixed $s$, we have
$$
 h(z)\le s\Delta_L+C\left(1+\lambda_K(S)+\Delta_K+
                    (1+\log[K:\mathbb Q])^E\right).                      \tag{1}
$$
The fixed-relative-degree $abc$ assertion supplied in the question implies this at $s=3/2$ by taking its parameter $n=1$ and relative degrees $r=1,2$. Enlarging $C,E$ accommodates both values of $r$; the normalized radical upstairs is at most $\lambda_K(S)$. The coefficient of this radical may be any fixed constant in (1).

**Odd-valuation lemma.** For an $S$-unit $w\in K\setminus\{0,1\}$, let $J$ be the normalized sum of the log norms of places outside $S$ and away from two where $v(1-w)$ is odd. Under (1),
$$
 J\ \ge\ h(w)/s-O_{s,C,E}\left(1+\lambda_K(S)+\Delta_K+
                         (1+\log[K:\mathbb Q])^E\right).                  \tag{2}
$$
Take $L=K(\sqrt{1-w})$ and $z=(1+\sqrt{1-w})/2$. Because $z(1-z)=w/4$, both are units off $S$ and two by their monic quadratic equation; also $h(w)\le2h(z)+\log8$. For a quadratic extension the relative discriminant at an odd place has valuation one exactly for odd valuation of $1-w$. At dyadic places, after removing an even uniformizer power from $1-w$, the polynomial discriminant bounds the exponent by $2v(2)+1$. Hence
$$
 \Delta_L\le\Delta_K+\tfrac12J+\tfrac12\lambda_K(S)+\tfrac32\log 2.
$$
The inequality holds as well when $L=K$. Inserting these estimates into (1) proves (2).

**Application to the whole Fermat curve, conditional proof draft.** The supplied all-fields slope-two assertion for point heights, together with (1) just at $s=3/2$ for critical values, gives the eventual exact minimum $p-5$ or $p-7$ as $p=5$ or $1\bmod6$. This gives a route to the eventual result that uses no all-fields radical-slope-one bound.

Indeed use the existing [slope-two reductions](finite-threshold.md#reduction-to-degree-at-most-four) through the two-orbit discriminant upper bound $0.503p^2m$ for lines and conics; those steps have no critical-value height input. For each remaining good critical point $Q$ take $K=\mathbb Q(Q)$, $w=x_Q^p+y_Q^p$, and the discarded places $S$ of the [local analysis](finite-threshold.md). There $w$ is a unit away from $S$, $[K:\mathbb Q]\le2p$, and $\Delta_K,\lambda_K(S)\ll1+m+\log p$, uniformly over the auxiliary curves of Mahler measure $m>1/4$. We have $h(w)\ge(p-1)h(y_Q)-O(1+m)$. If $w=1$ the last inequality alone allows us to set its contribution to zero with the same error. The [quadratic local coordinate](finite-threshold.md) gives a tame ramified pair at **every** good odd positive valuation. The place of the point field contributes its residue degree to the discriminant. Distinct closed centers give distinct places. This is where the use of odd valuations in (2) is essential.

The local step also follows directly by rescaling the critical coordinate. If $v(w(Q)-1)=2k+1$, write $w(Q)-1=\pi^{2k}c$ with $v(c)=1$. Substituting $T=\pi^k U$ into $w(Q)-1+T^2u(T)$ and dividing by $\pi^{2k}$ gives $c+U^2u(\pi^kU)$. Its reduction has order two and its constant term has valuation one. Its Weierstrass polynomial is therefore an Eisenstein quadratic. This covers every odd valuation without taking a square root of a power series. More generally the same substitution works for contact order $r$ and constant valuation $rk+1$ in a chart with exact equation $w(Q)-1+T^ru(T)$. [Lean proof of rescaling, preparation and irreducibility](CriticalDisk.lean)

Sum (2) over the $O(p)$ geometric critical points. The [critical-height theorem](critical-height.md) gives $\sum h(y_Q)=(p-1)m+O(\log(2pH))$, where $H\ll e^m$ in these degrees. The total error after division by $p^2m$ tends to zero uniformly even with the fixed exponent $E$ in (1). Thus the lower coefficient is at least $1/s=2/3$, giving the contradiction. The point and orbit conclusions then follow from the geometric argument in the original proof. The constants in the supplied degree-two relative statement are large; this implication supplies no smaller numerical cutoff here.

In fact the same eventual implication holds with any fixed critical slope $0<s<2$, using the point-height inequalities at all slopes tending to two. Suppose an unbounded sequence of counterexamples survives the fixed-slope reduction to two orbits. In the notation of the [two-orbit estimate](finite-threshold.md#reduction-to-degree-at-most-four), pass to limits of $z_i=2d_i/(ep)$ and $v_i=e\eta_i/(2m)$ for the two orbits. The degrees give $z_i$ bounded away from zero, and the height budget then bounds $v_i$. For each fixed point slope $\sigma>2$ from the supplied sequence, the determinant and point-height inequalities give $(\sigma z_i-1)v_i\ge\sigma z_i/4$ in this limit. The errors depending on that fixed slope vanish because $m>1/4$ here and the degree error is polylogarithmic in $p$. Taking $\sigma\downarrow2$ yields $2z_i>1$ and
$$
 z_i v_i\ge\frac{z_i^2}{2(2z_i-1)}
 =\frac12+\frac{(z_i-1)^2}{2(2z_i-1)}.
$$
Since $\sum z_i v_i\le1$, both $z_i=1$ and both $v_i=1/2$. The determinant upper bound $\sum z_i^2v_i-\sum z_i^2/4$ tends to $1/2$. Thus every critical lower coefficient $1/s>1/2$ gives a contradiction. This identifies exactly where the argument loses its strict margin at slope two. [Equality case in Lean](../mirimanoff/ResultantBudget.lean)

## The ramification weight for higher contact orders

For a fixed integer $r\ge2$, suppose (1) holds at slope $s>0$ for relative degrees through $r$, with constants allowed to depend on $r$. For $w\ne0,1$ an $S$-unit put
$$
 J_r=\frac1{[K:\mathbb Q]}\sum_{v\notin S,\ v\nmid r}
       \big(r-\gcd(r,v(1-w))\big)\log N v.
$$
Then
$$
 J_r\ge h(w)/s-O_{r,s,C,E}\big(1+\lambda_K(S)+\Delta_K+
                       (1+\log[K:\mathbb Q])^E\big).
$$
The weight is zero at a zero valuation. At $r=2$ it counts exactly the odd valuations. The supplied fixed-relative-degree statement gives each fixed $s=1+1/(n+1)$.

To prove this take a primitive $r$th root of unity $\zeta$, set $K'=K(\zeta)$ and take $\alpha^r=1-w$ and $L=K'(\alpha)$. Then $[L:K']\le r$. Off $S$ and the primes over $r$, $\alpha$ is integral and every $\alpha-\zeta^j$ is a unit since their product is $-w$. Hence $z=(\alpha-1)/(\zeta-1)$ and $1-z$ are units there. The elementary height inequalities give $h(w)\le r h(z)+O_r(1)$. The base change to $K'$ costs $O_r(1)$ in normalized log discriminant and multiplies the degree by at most $\varphi(r)$.

At a place $v\nmid r$ the cyclotomic base change is unramified. In the maximal unramified extension each unit has an $r$th root by Hensel's lemma, so the ramification index from adjoining $\alpha$ is $r/\gcd(r,v(1-w))$. The normalized tame different contributes $1-1/e$ times the normalized prime weight. Thus $\Delta_L\le\Delta_K+J_r/r+\lambda_K(S)+O_r(1)$. To see the uniform error at the primes over $r$, the total local degrees over $K$ are bounded by $r\varphi(r)$. Over the unramified part a uniformizer has an Eisenstein minimal polynomial of degree $e$. The terms of its derivative at that uniformizer have distinct valuations modulo $e$, so the different exponent is at most $e-1+v_L(e)$. After normalization the primes over $r$ cost at most $\sum_{\ell\mid r}\log\ell+\log((r\varphi(r))!)$. This also bounds the base-change cost above. Apply (1) over $L/K'$ to $z$ and multiply by $r$. [Different of a local extension and the derivative formula](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf)

In a smooth local chart with equation $c+T^r u(T)$, $u(0)$ a unit and residue characteristic prime to $r$, this is exactly the discriminant weight of the $r$ branches when $v(c)>0$. Indeed $u(T)/u(0)$ has an $r$th root with constant term one. After the corresponding invertible change of parameter the geometric branches have common tame index $e=r/\gcd(r,v(c))$, even when they belong to several local fields. Summing the tame discriminant exponents over those local factors gives $(1-1/e)r=r-\gcd(r,v(c))$. The Fermat application above needs only $r=2$.

## A linear bound in the largest orbit

In the fixed-degree setup of the [dominant-factor argument](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve), write $e$ for the auxiliary degree, $d_i,\eta_i$ for the non-torsion orbit degrees and heights, repeating multiplicities. Retain its coarse uniform bound $d_i\gg_e p$, $m\gg_e1$, and its exclusions of components through coordinate vertices. Set $z_i=d_i/(ep)$, $t_i=e\eta_i/m$ and $z_*=\max_i z_i$. Then
$$
                \mathcal D/(p^2m)\le z_*+o_e(1),                         \tag{3}
$$
where $\mathcal D$ sums log field discriminants over the distinct orbits.

In fact $\sum_i z_i=1+O_e(1/p)$. Bézout counts $ep$ intersections. Nonrational cusps are excluded by their degree and intersection with the coordinate axes, and the rational cusps have contact at most $e$ since their tangent lines are excluded. A nonstandard torus torsion point has degree at least $2(p-1)$; the fixed-degree determinant upper bound for its log root discriminant would be negative at height zero. At the standard sixth-root points the [local multiplicity bound](critical-height.md#which-roots-to-count) gives order $O_e(1)$. The height budget gives $\sum_i z_it_i\le1+O_e(1/(pm))$. Since $z_i\gg_e1$, each $t_i=O_e(1)$ and the number of terms is bounded. The determinant inequality for an individual orbit reads
$$
 0\le\frac{\log|\operatorname{Disc}K_i|}{p^2m}
          \le z_i^2(2t_i-1)+O_e(\log(2p)/p).
$$
It follows that each $v_i=z_i(2t_i-1)$ has negative part $O_e(\log(2p)/p)$. Also $\sum v_i=2\sum z_i t_i-\sum z_i\le1+o(1)$. Apply $z_i\le z_*$ to the positive parts and sum, obtaining (3) even with repeated orbits. [Finite-sum inequality in Lean](../mirimanoff/ResultantBudget.lean)

For example the original critical-place bound at radical slope $1+\epsilon$ has coefficient $(1-\epsilon)/(1+\epsilon)$. In this setup it now gives $\liminf z_*\ge(1-\epsilon)/(1+\epsilon)$. At slope $101/100$ this is $99/101$, over 98 percent. For the distinguished line, the same linear bound holds with only the indicated cyclotomic hypothesis and no coarse point-degree assumption: all factors satisfy $2h>A$ by the [sixfold height estimate](../mirimanoff/factor-resultant.md#from-the-derivative-to-the-resultant). Indeed $A\le(\log3)/3$ by Jensen's inequality on the positive cosine arc, and that height proof gives $h\ge\frac12\log u$ with $u^3-u^2-1=0,\ u>3^{1/3}$. Summing the unnormalized line determinant inequality then has nonnegative weights $d_i(2h_i-A)$ and total weight at most $pA+O(1)$; its $O(p\log p)$ errors need no lower bound on the individual degrees.
