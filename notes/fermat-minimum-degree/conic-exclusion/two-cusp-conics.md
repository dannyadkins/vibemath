# An irreducible Fermat section through two rational cusps

Let $p\ge5$ be prime, let $\lambda=u/v\ge0$ be in lowest terms with $v>0$, and assume $p\nmid v(u+v)$. On the Fermat curve $X^p+Y^p=Z^p$, the conic
$$
 X^2+Y^2+\lambda(X+Y-Z)^2=Z^2
$$
meets $(1:0:1)$ and $(0:1:1)$ with multiplicity two each. **The entire remaining intersection is a single closed point of degree $2p-4$ over $\mathbb Q$.** This holds unconditionally. In particular the unit circle has this property at every prime $p\ge5$. The parameters may vary with $p$. Lean proves irreducibility of the residual polynomial and the field-degree inequality for the original Fermat coordinates. [Formal proof](TwoCuspConic.lean)

There is a larger range with an explicit threshold. Allow any rational $\lambda=u/v$ in lowest terms with $v>0$ and $p\nmid v(u+v)$. The only possible residual closed-point degrees are $p-2$ and $2p-4$. If
$$
                 (1+\lambda)p(p-1)>16,
$$
there is exactly one residual orbit of degree $2p-4$. In particular this holds eventually for **each fixed rational $\lambda>-1$**. For the nonnegative parameters the threshold is automatic at $p\ge5$. The field-degree alternatives, the threshold, and the degree lower bound over a number field are all checked by Lean.

For the full pencil, including bad reduction, a [coordinate valuation argument](#a-restriction-on-the-field-of-every-low-degree-fermat-point) bounds the number of reducible fibers by $O(H^{3/2})$ among reduced parameters $a=2/(1+\lambda)$ of height at most $H$, uniformly in the prime exponent. The [local degree table](#local-factor-degrees-at-the-exponent-prime) covers every nondegenerate rational fiber at 29. These two extensions have manuscript proofs.

## Why an even-degree polynomial must be irreducible

Put $d=2v$, $e=u+v$ and take the coordinate $t=(x+y-1)/(1-x)$. The conic is parametrized by
$$
 A=e t^2+d t,\qquad B=d(1+t),\qquad Q=B+e t^2,qquad (X:Y:Z)=(A:B:Q).
$$
These quadratics have no common projective zero. At every finite parameter $Q-A=d$ and the parameter is recovered as $(A+B-Q)/(Q-A)$. At infinity the image is $(1:0:1)$. The parameter zero gives $(0:1:1)$. Thus the field of any finite point is the field of its parameter, including when the image is at infinity in the original plane.

Write $H=A^p+B^p-Q^p$ and $R=H/t^2$. At zero use $Q-B=e t^2$ and at infinity use $Q-A=d$. The difference-of-powers identity gives
$$
 \deg R=2(p-2),\qquad R(0)=-epd^{p-1},\qquad \operatorname{lc}R=-dpe^{p-1}.
$$
Reduction modulo $p$ gives $\bar R=d t^{p-2}$, since $A+B-Q=dt$. Both end coefficients have valuation exactly one. If $R=g h$ with two integral factors of positive degree, both reductions are nonzero monomials. At least one factor has nonzero constant term modulo $p$, so that factor reduces to a constant. Its leading coefficient must then vanish modulo $p$. The other leading coefficient survives, since the leading coefficient of $R$ has valuation one. That factor therefore has degree $p-2$ over $\mathbb Q$, and so does its complement. Gauss's lemma handles rational factorizations and integer content.

Each putative factor has odd degree. For real $t$, $Q>0$ and
$$
 Q^2-A^2-B^2=d(2e-d)t^2\ge0 .
$$
Hence $x=A/Q$ and $y=B/Q$ lie in the closed unit disk. A real solution of $x^p+y^p=1$ in that disk has to be $(1,0)$ or $(0,1)$, because $x^p\le |x|^2$ and $y^p\le |y|^2$, with equality in the sum only at these two points. Both double cusps were removed. The residual polynomial has no real root, so the proposed odd-degree factors cannot exist. This proves the assertion.

The residual point is non-torsion. A coordinate cusp has degree one or $p-1$. At a torus torsion point the two $p$th powers are conjugate primitive sixth roots, so each affine coordinate has order $6$ or $6p$. The generated cyclotomic field then has degree two or $2(p-1)$. Each of these degrees differs from $2(p-2)$ for $p\ge5$.

At $p=29$, both $\lambda=0$ and $\lambda=3/7$ give one rational orbit of degree 54. PARI factors each residual polynomial over $\mathbb Q_{29}$ as two factors of degree 27. The certificate also checks the residual shapes for 111 eligible choices with $5\le p\le97$. [Exact computations](check_conic_pencils.gp)

## The threshold near the degenerate parameter

Put $h=e/d=(1+\lambda)/2$. Suppose $h>0$ and a residual point is real. At its finite parameter $t\ne0$ we have $A=Q-d<Q$ and $B=Q-e t^2<Q$. The equation $A^p+B^p=Q^p$ and oddness of $p$ imply $Q>0$. Thus $x,y<1$, and the Fermat equation forces $x,y>0$. Interchange them so $y\le x$. Write $s=x+y-1$ and $u_0=1-x$. Direct substitution in the conic gives
$$
       (1-x)(1-y)=h s^2,\qquad s=dt/Q\ne0.
$$
Since $x^p\ge1/2$, the geometric series for $1-x^p$ gives $p u_0\le2y^p$. In particular $u_0\le 2y/p\le y/2$ and $s=y-u_0\ge y/2$. The geometric series for $1-y^{p-1}$ gives $(p-1)(1-y)y^{p-2}\le1$. Consequently
$$
 p(p-1)(1-x)(1-y)\le 2 y^2 (p-1)(1-y)y^{p-2}\le2y^2\le8s^2 .
$$
A residual real point therefore requires $p(p-1)h\le8$. This proves the threshold, since a proper rational factor has odd degree. The degree alternatives themselves only use reduction modulo $p$ and hold for either sign of $h$. At $p=29$ the parameter $-49/50$ satisfies the strict inequality. At $-9999/10000$ a Sturm count gives two real residual roots, while exact rational factorization still gives one degree-54 orbit. This is a limit on the real-root argument. The two singular reductions for this pencil are treated below.

## A coefficient prime on either side of the real cutoff

Write $a=d/e=2/(1+\lambda)$ in lowest terms. Assume $p\nmid de$ as above. If a prime $q$ occurs to **positive odd order** in $a$, the residual section is irreducible, for either sign of $a$. In particular at every even integer $\lambda$, including $-2$, every prime $p\ge5$ with $p\nmid(1+\lambda)$ gives the full orbit. At $\lambda=-2$ this includes every prime $p\ge5$.

Here is a local proof. Enlarge a completion at $q$ to contain $b=\sqrt a$, and write $t=bU$. After cancelling scalar factors the residual polynomial is
$$
 \frac{(U^2+bU)^p+(1+bU)^p-(1+U^2+bU)^p}{U^2}.
$$
Its coefficients are integral at $q$ because $b$ is integral there. Its degree is $2p-4$, and its leading and constant coefficients both equal $-p$. Since $q\ne p$, every root $U$ is a unit at $q$, by applying the monic integrality test in both directions. Consequently every root of the original section has $v_q(t)=v_q(a)/2$, where the valuation extends $v_q(q)=1$. The product of the roots of any rational factor lies in $\mathbb Q^\times$. Its valuation must be an integer. Every rational factor therefore has even degree, whereas a proper factor would have odd degree $p-2$. [Lean local valuation and degree proof](TwoCuspLocal.lean)

For reduced $u/v$, the positive numerator of $|a|$ is $2v/\gcd(2,u+v)$. A possible split thus requires that $v$ be a square or twice a square. Among eligible pairs $|u|,v\le H$ there are $O(H^{3/2})$ possible exceptions, uniformly in $p$, by counting the denominators and then the numerators. For each fixed $p$, the eligible reduced pairs have positive density and order $H^2$. Hence density one of these good rational conics have a single residual orbit, even when the conic has additional real intersections.

## A fixed hyperelliptic obstruction for the remaining parameters

For a test independent of the choice of a coefficient prime there is also an obstruction over $\mathbb Q$ itself. For each fixed prime put
$$
 H_p(T)=2(1+T)^p-(2+T)^p,\qquad B_p(S)=H_p(\sqrt S)H_p(-\sqrt S)\in\mathbb Z[S].
$$
A split at any good parameter forces a rational point on the single curve
$$
                         Y^2=-aB_p(a),\qquad a=2/(1+\lambda).
$$
This is a necessary condition. Its derivation and the genus calculation below are manuscript arguments.

Indeed exchanging $x$ and $y$ sends $t$ to $a/t$. This can be checked from $t=(x+y-1)/(1-x)$ and $(1-x)(1-y)=(x+y-1)^2/a$. The same involution acts on projective parameter roots. A fixed residual root would have $t^2=a$ and $A=B$. It would give $x=y$ with $2x^p=1$, since at such a point $Q=0$ would force $A=B=0$. But $x^{-1}$ then has Eisenstein polynomial $T^p-2$ and cannot lie in the field of degree at most two generated by $t$. Thus there are no fixed roots. If the section splits, its two degree-$(p-2)$ factors are irreducible by the degree alternatives. The involution cannot preserve either root orbit since its cardinality is odd. It exchanges them, ruling out a repeated factor as well.

For one factor $g$ we now have $R(t)=c\,g(t)t^{p-2}g(a/t)$ with $c\in\mathbb Q^\times$. Set $r^2=a$ and evaluate at $r,-r$. Since $p-2$ is odd, $-aR(r)R(-r)$ is a rational square. In the original parametrization $R(\pm r)=d^p H_p(\pm r)/a$. This gives the proposed square condition.

The curve has genus $(p-1)/2$. Each root $r$ of $H_p$ satisfies $((2+r)/(1+r))^p=2$, and the fractional linear transformation is invertible there. Hence $\mathbb Q(r)\cong\mathbb Q(2^{1/p})$ and has prime degree $p$. The subfield $\mathbb Q(r^2)$ is the same field, since the relative degree is at most two. Thus $B_p$ has degree $p$ and is irreducible up to its scalar factor. Also $B_p(0)\ne0$, so the double cover is branched at $p+1$ distinct finite points. At exponent 29 this gives a genus-14 curve with the same degree-29 field already appearing in the project's class-group calculations. PARI finds just the affine point $(0,0)$ through parameter height $10^7$, searching all reduced $a$ whose numerator and denominator have absolute value at most that bound. The square obstruction therefore excludes every good split fiber in this box. The rational points at arbitrary height have yet to be determined. [PARI height-bound specification](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Hyperelliptic_curves.html#hyperellratpoints) For $a=-1$ ($\lambda=-3$), the square target is $6\bmod7$, proving irreducibility despite the presence of two real residual roots. [Arithmetic and Sturm checks](check_conic_pencils.gp)

## Local factor degrees at the exponent prime

The following manuscript argument determines the factor degrees over $\mathbb Q_{29}$ in **every** nondegenerate rational fiber of this pencil. It also gives a formula at every exponent prime $p\ge5$ on the side $v_p(a)\le0$. Local factors in different completions can belong to a single rational orbit.

Write $n=p-2$ and scale the pair $(d,e)$ so it is primitive at $p$, with $a=d/e\ne0$. First suppose $v_p(a)=-k\le0$. Then $d$ is a unit and $v_p(e)=k$. The binomial expansion gives
$$
 R(t)=d^pt^n+
 \sum_{j=1}^{p-1}\binom pj e^jd^{p-j}t^{2j-2}
       \big[t^{p-j}-(1+t)^{p-j}\big].
$$
Every correction is divisible by $p^{k+1}$ and $R(0)=-pe d^{p-1}$ has valuation exactly $k+1$. The edge from $(0,k+1)$ to $(n,0)$ therefore has just its two endpoints on it. Exactly $n$ roots have valuation $(k+1)/n$. Interchanging the two cusps sends $t$ to $a/t$ and gives the remaining $n$ roots, of valuation $-k-(k+1)/n$. The two slopes are distinct.

Put $g=\gcd(n,k+1)$, $m=n/g$ and $l=(k+1)/g$. For a root on the positive-valuation edge, $t^m/p^l$ reduces to a root of $V^g-c$, with $c=\overline{e/(dp^k)}\ne0$. Each geometric root of $V^g-c$ occurs for exactly $m$ roots $t$. To see this choose $\theta^m=p^l$ and rescale $t=\theta U$. After division by $p^{k+1}$ the edge reduces to $\bar d^p(U^n-c)$, with $n$ simple roots. Hensel's lemma lifts each of them, and $t^m/p^l=U^m$. If a residual Frobenius orbit has size $f$, its $mf$ lifts form a Galois-stable set. Any one lift generates a field with ramification index divisible by $m$ because $v_p(t)=l/m$ is reduced, and residue degree divisible by $f$ because of $t^m/p^l$. Its degree is at least $mf$, so these lifts form exactly one orbit. The other edge has identical factor degrees by the rational involution.

Since $g\mid p-2$, powering by $g$ is bijective on $\mathbb F_p^\times$. The degrees of $V^g-c$ are consequently those of $V^g-1$. For each $h\mid g$ put $f_h=\operatorname{ord}_h(2)$ with $f_1=1$. Indeed $p\equiv2\pmod h$. The complete degree list contains **$2\varphi(h)/f_h$ factors of degree $m f_h$** for every $h\mid g$. In particular when $g=1$ every positive rational factor has degree $p-2$ or $2p-4$, including fibers with $p\mid e$. At $p=29$ this extends that restriction to all $k\ge0$ with $k\not\equiv2\pmod3$.

Now suppose $v_p(a)=k>0$ and put $b^2=a$, $t=bU$. Divide the polynomial in the coefficient-prime proof by $p$. Its endpoints become $-1$, and its reduction in the residue field is $-P_p(U^2)$ where
$$
             P_p(Z)=\frac{(1+Z)^p-1-Z^p}{pZ}\pmod p.
$$
In the binomial expansion every term involving $b^j$, $0<j<p$, has coefficient divisible by $p$ before this division. The sole possible $b^p/p$ coefficient also vanishes on reduction since $pk/2>1$. In particular every root has $v_p(t)=k/2$. Odd $k$ forces even point-field degrees.

At 29, $P_{29}$ is squarefree, has nonzero constant term, and has irreducible factor degrees $1,2,8,8,8$. For odd $k$ the extension by $b$ is ramified quadratic. The inertia action changing the sign of $b$ exchanges the two residues $\pm U$ above each root of $P_{29}$. Indeed inertia acts trivially on residues, while $\sigma(t)/b=(\sigma(b)/b)\sigma(U)$. Frobenius acts transitively on each orbit of their squares and each signed residue lifts uniquely by Hensel's lemma. Thus each degree $f$ downstairs gives one degree $2f$ over $\mathbb Q_{29}$. For $k=2j$ write $a=29^{2j}c$ with $c$ a unit. Scaling by $t=29^j T$ gives residues satisfying $P_{29}(T^2/\bar c)=0$ with simple roots, so factorization over $\mathbb F_{29}$ gives the local degrees directly. There are just two square classes of $\bar c$.

| Condition at 29 | Degrees of the residual factors over $\mathbb Q_{29}$ |
|---|---|
| $v_{29}(a)=-k\le0$, $\gcd(27,k+1)=1$ | $27,27$ |
| Same, gcd $3$ | $9,9,18,18$ |
| Same, gcd $9$ | $3,3,6,6,18,18$ |
| Same, gcd $27$ | $1,1,2,2,6,6,18,18$ |
| $v_{29}(a)>0$ odd | $2,4,16,16,16$ |
| $v_{29}(a)=2j>0$, $29^{-2j}a$ a square modulo 29 | $1,1,2,2,8,8,16,16$ |
| $v_{29}(a)=2j>0$, $29^{-2j}a$ a nonsquare modulo 29 | $2,2,2,8,8,16,16$ |

The table imposes a subset-sum condition on each rational factor. For instance, a fiber with odd positive valuation cannot contain a closed point of degree 24, but its local degrees allow 22. The [PARI certificate](check_conic_pencils.gp) checks the finite-field factorizations, both extreme coefficients and slopes in the negative-valuation cases, and representative local factorizations.

## A restriction on the field of every low-degree Fermat point

Here is a second argument, in the coordinates of the whole Fermat curve. It gives a density-one irreducibility theorem over **all** rational parameters $a$, including both singular reductions at $p$. This section is a manuscript proof.

Use signed coordinates $X^p+Y^p+Z^p=0$, put $S=X+Y+Z$, and consider the three permutations of
$$
                   a_Z=\frac{S^2}{(X+Z)(Y+Z)} .
$$
Take an off-line point with nonzero coordinates in a number field $L$ of degree $D\le n=p-2$. Every pair sum is nonzero, since a zero pair sum would force a zero coordinate. Its three $a_i$ are nonzero elements of $L$. For any finite place $w$, write $v_w$ for the integer valuation and choose projective coordinates integral at $w$ with at least one unit.

If no pair sum has positive valuation, every $v_w(a_i)=2v_w(S)$ is even and nonnegative. If some pair sum, say $Y+Z$, has positive valuation, reduction of the Fermat equation forces $v_w(X)=h>0$, and $Y,Z$ are units. The other pair sums are units. Put $j=v_w(Y+Z)>0$ and let $E=v_w(p)$. Then
$$
                   p h = j+E.
$$
Indeed expand $Y^p+Z^p$ after writing $Y=-Z+(Y+Z)$. The linear term has valuation $E+j$. Away from $p$ every higher term has valuation at least $2j$. Above $p$ the intermediate terms have valuation at least $E+2j$, and the last term has valuation $pj>E+j$ since $E\le D\le p-2$. Hence there is no cancellation at the linear term. In particular $j>h$, so $v_w(S)=h$. The three valuations of the conic parameters are
$$
                     2h,\qquad E-nh,\qquad E-nh .
$$
This shows that in $L$ the positive part of each parameter's divisor at finite places is even. Away from $p$ its negative part is divisible by $n$. Above $p$, its negative values are congruent to the ramification index modulo $n$. If $D<n$, no $a_i$ can be a unit above $p$: in the first case $S$ reduces to zero by Frobenius, and in the second case $E<n$. None of these field statements requires that any parameter be rational.

**Consequences for rational fibers.** Suppose $a=a_Z\in\mathbb Q^\times$ in lowest terms and the residual section has a closed point of degree $D\le n$. If $D$ is odd, the absolute numerator of $a$ is a square. Indeed at every numerator prime $q$ all $e_w v_q(a)$ are even. Sum with weights $f_w$ and use $\sum_{w\mid q}e_wf_w=D$. If $D<n$, set $r=n/\gcd(n,D)>1$. For every denominator prime $q\ne p$ the same sum gives $r\mid v_q(1/a)$. At $p$ a unit is impossible. If $k=v_p(1/a)>0$, then $r\mid k+1$. Thus the positive denominator of $a$ has one of the two forms
$$
                         b^r\quad\text{or}\quad p^{r-1}b^r
                \qquad (b\in\mathbb Z_{>0}).
$$
In particular at $p=29$ a point of degree below 27 in any rational fiber requires a denominator that is a cube or $29^2$ times a cube. Its numerator or denominator must be divisible by 29. The exponent $r$ strengthens this to ninth or twenty-seventh powers for the corresponding values of $D$.

**Counting fibers.** Reducibility supplies a factor of degree $D\le n$. If $D=n$, the numerator is a square since $n$ is odd. For $D<n$ one of the two denominator tests holds with $r$ replaced by an odd prime divisor of $r$. Among $1\le v\le H$ there are $O(H^{1/3})$ such denominators uniformly in $p$. For either form the exponent three contributes at most $H^{1/3}$ possibilities. Exponents at least five with $b\ge2$ contribute $O(H^{1/5}\log(2H))$, and $b=1$ supplies one or $O(\log(2H))$ further values. Consequently among reduced parameters $a$ of naive height at most $H$, at most $O(H^{4/3})$ can contain a point of degree **below** $p-2$, and at most $O(H^{3/2})$ can be reducible. Both constants are absolute. Since the total number of parameters is of order $H^2$, almost every rational member has one degree-$(2p-4)$ orbit, for each $p$ and uniformly in $p$. The square and power restrictions are necessary conditions, and do not identify all exceptions.

For a fixed $p\ge7$ there is a stronger **qualitative** conclusion already in the literature. Debarre and Klassen's finiteness theorem for smooth plane curves gives finitely many Fermat points of degree at most $p-2$. Every reducible fiber has such a residual point, and each of these points determines its parameter $a$ uniquely. Thus even finiteness of the exceptional fibers at fixed $p$ is known by this argument. The explicit denominator and numerator restrictions above and their estimates uniform in $p$ are the extra information. In the good fibers the displayed hyperelliptic obstruction also gives a specific lower-genus curve on which to seek a finite, certified list. [Debarre and Klassen, Points of Low Degree on Smooth Plane Curves](https://arxiv.org/abs/alg-geom/9210004)

## Conditional effective enumeration at a fixed exponent

Assume the supplied `MordellPlaneCurves.Statement`, in its explicit plane-height form. For the good fibers the square obstruction gives a direct height bound. The polynomial $Y^2+aB_p(a)$ has total degree $p+1$, is geometrically irreducible, and its smooth model has genus $(p-1)/2$. Its integer coefficients have logarithmic heights at most $2(p+1)\log 3$: the sum of the absolute coefficients of $H_p$ is at most $2\cdot2^p+3^p$, and the corresponding norm is submultiplicative in $H_p(T)H_p(-T)$. Thus with $M=15(p+1)$ the supplied rational plane bound gives
$$
              h(a)\le M^{2\cdot10^9}\big(1+2(p+1)\log3\big)
                             + M^{4\cdot10^{16}}.
$$
Enumerating the reduced fractions up to this *logarithmic* height and testing the residual polynomials gives a terminating algorithm for every good split at fixed $p$. At 29 the certificate computes the maximum absolute coefficient as $33426584539521941040$, so one may take $M=450$ and the actual logarithm of this integer as coefficient height. Even this sharper bound is far beyond the verified height box.

There is a separate effective reduction covering **every** rational fiber at fixed $p\ge7$. More generally, suppose $C/\mathbb Q$ is a smooth projective geometrically integral curve with only finitely many closed points of degree at most $k$, and let $f:C\to\mathbb P^1$ be a given finite morphism. Under plane effective Mordell one can compute all rational $t$ whose fiber has a closed point of degree at most $k$.

Compute and treat the finitely many rational branch values directly. Remove the full geometric branch locus from the base. On the resulting open use the finite étale cover that parametrizes unordered $j$-element subsets of a fiber, for $1\le j\le\min(k,\deg f)$. Concretely, take the $j$-fold fiber product over the unbranched open, delete the pairwise diagonals, and quotient by coordinate permutations. Factor the resulting cover and normalize each component in its projective completion. A rational point of the cover is precisely a Galois-stable subset in a rational fiber. Such a subset contains a closed point of degree at most $j$. There are finitely many possible fiber values by hypothesis; each cover is finite over the base. Adding the points over the omitted branch values still gives a finite set of rational points. Components with a larger constant field have none on their smooth models.

For each geometrically integral component of genus at least two, compute a birational plane model by a generic projection and use the assumed plane height bound to enumerate its rational points, checking the finitely many exceptional places of the projection separately. A genus-zero component has no rational point, since one would give infinitely many. For a genus-one component $Y$, compute its Jacobian $J$, take a rational divisor $H$ of positive degree $s$ from a hyperplane section, and form the morphism $P\mapsto[sP-H]$. If $Y$ has any rational point, it identifies with $J$ over $\mathbb Q$ and finiteness forces rank zero. Hence every rational point of $Y$ maps into the computable finite group $J(\mathbb Q)_{\mathrm{tors}}$. The morphism is a translate of multiplication by $s$ over the algebraic closure. Compute its finite inverse image of the rational torsion and test the points for rationality. The construction also returns an empty list when the component has no rational points. It requires no prior decision on solubility of the genus-one curve or on the rank of its Jacobian.

Apply this with $f=a_Z$, of degree $2p-4$, and $k=p-2$, using Debarre and Klassen for the finiteness hypothesis. Every reducible unbranched rational fiber contains such a closed point, and every such point makes that fiber reducible. Factor the finitely many branch fibers separately, omitting the degenerate parameters $0,\infty$. This gives a conditional, terminating procedure for the exact exceptional set of this pencil. Its subset covers can already have degree $\binom{54}{27}$ at 29. The genus-14 obstruction and the local tests above avoid constructing these covers in many cases. No all-height exceptional list at 29 has been computed here.

## Other diagonal conics

For $a x^2+b y^2=c$, use $t=x/y$, $S=1+t^p$, and $R=a t^2+b$. For odd $p=2m+1$ and $cRS\ne0$, the exact equation for the ratio is $c^p S^2-R^p=0$. Recover $y=R^m/(c^m S)$ and $x=ty$ in the same field. For this eliminant $F$ one has
$$
 R F'-p R'F=2pc^p t S(b t^{p-2}-a).
$$
For $x^2+r y^2=1$, at a nonzero critical ratio with $r t^{p-2}=1$, put $z=r/t^2$. Then $z^{p-2}=r^p$ and $r^2(t^2+r)^{p-2}=(1+z)^{p-2}$. This reduces the nontrivial critical ratios to one binomial family even for a moving coefficient. The general irreducibility and discriminant estimates for those ratios remain open here. [Lean identities and field-preserving reconstruction](DiagonalConicSection.lean)

## Verification

From the pinned Lean project in `notes/uniform-fermat/lean`, run

```sh
d=../../fermat-minimum-degree/conic-exclusion
lake build Mathlib.FieldTheory.IsRealClosed.Real Mathlib.FieldTheory.Finite.Basic Mathlib.RingTheory.Polynomial.GaussLemma Mathlib.NumberTheory.NumberField.Basic Mathlib.FieldTheory.Minpoly.Finite Mathlib.Tactic
out=.lake/build/lib/lean
lake build Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification Mathlib.RingTheory.RamificationInertia.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Algebra.GCDMonoid.Finset Mathlib.RingTheory.Polynomial.UniqueFactorization
for name in CuspTangentPower TwoCuspConic TwoCuspLocal; do
  lake env lean -R "$d" -o "$out/$name.olean" "$d/$name.lean" || exit 1
done
lake env lean "$d/DiagonalConicSection.lean"
gp -fq -s 100M "$d/check_conic_pencils.gp"
```
