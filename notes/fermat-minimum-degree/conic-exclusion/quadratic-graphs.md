# A uniform discriminant bound and exact orbit count on rational parabolas

Let $p\ge11$ be prime and $G=aX^2+bX+c$, with $a\in\mathbb Q^\times$, $b,c\in\mathbb Q$. Write $(a,b,c)=(A,B,C)/D$ in primitive integers with $D>0$. Put $H=\max(|A|,|B|,|C|,D)$, $L=\log(2pH)$ and
$$
 M=m(DY-AX^2-BX-C)=\log D+\int_{|z|=1}\log^+|G(z)|\,d\mu(z),
$$
where $\mu$ is normalized arclength and $m$ is logarithmic Mahler measure. Write $F=X^p+G^p-1$ and $\mathcal D=\sum_K\log|\operatorname{Disc}K|$, one summand for each distinct rational irreducible factor of $F$ with its root field $K$. Isomorphic fields from different factors are counted separately. The coefficients may vary arbitrarily with $p$.

**Conditional proof draft.** Suppose $M>0$. Use the supplied explicit radical-slope-one inequality just at the critical values of $X^p+G^p$. Then, uniformly over these graphs as $p\to\infty$,
$$
     \mathcal D=p^2M+O(p^2M/\log\log p).
$$
There is a single factor of degree $2p-O(p/\log\log p)$, and the sum of degrees of all the other factors, including repeated multiplicities, is $O(p/\log\log p)$. The lower discriminant estimate below uses a one-variable argument, including at the primes of denominators. It applies to repeated sections. With just the fixed slopes tending to one, the relative errors are $o(1)$.

Apply in addition a single fixed all-fields height inequality at the actual Fermat points. For all sufficiently large primes, **each graph with $M>0$ has exactly one non-torsion closed point**. Its multiplicity is one and its degree is
$$
 2p-\mathbf1_{c=1}(1+\mathbf1_{b=0})
    -\mathbf1_{a+b+c=0}
    -2\mathbf1_{b=-a-1,\ c=a+1}.                                        \tag{1}
$$
Thus positive-measure rational quadratic graphs contribute no points of smaller non-torsion degree for these exponents, uniformly even in the coefficients. For example $G=1-X^2$ has a double cusp at zero and a simple cusp at one, leaving degree $2p-3$. This draft verifies one family in the [whole-curve argument](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve). There are other rational conics, as well as lines and higher-degree auxiliary curves.

## The critical heights from a one-variable logarithmic derivative

Put $n=p-1$, $U=X^n+G^nG'$, $J=nG'(XG'-G)+XGG''$, and $V=G-XG'$. The leading coefficient of $J$ is $2pa^2$. The two identities
$$
            F'=pU,\qquad XG U'-nG U=G^nJ                                   \tag{2}
$$
recover both summands of $U$ from $U,U'$. At each root $s$ of $U$ let $y=G(s)$ and $w=s^p+y^p=y^n V(s)$.

For any nonzero complex polynomial $P$ of degree $r$,
$$
 \int_{|z|=1}\log(1+|P'(z)/P(z)|)\,d\mu(z)\le 2\log(1+C r)               \tag{3}
$$
with an absolute $C$. Indeed $P'/P=\sum_\alpha1/(z-\alpha)$ with multiplicities. The arc estimate $\mu\{|z-\alpha|<u\}\ll u$ for $0<u\le1/2$, uniformly in $\alpha$, gives $\int|z-\alpha|^{-1/2}\,d\mu\le C$ by the layer-cake formula. Use $(1+|\sum t_i|)^{1/2}\le1+\sum|t_i|^{1/2}$ and Jensen's inequality for the logarithm. Roots on the circle only contribute integrable singularities.

On $|z|=1$, use (2) to write $G^n=U(zG U'/U-nG)/J$ and $z^n=U-G'G^n$. Consequently
$$
 \max(1,|G|^n)\le |U|\,C p(1+H)^2(1+|U'/U|)\max(1,|J|^{-1})
$$
almost everywhere. Since $D^2J$ is a nonzero integer polynomial, $m(J)\ge-2\log D$. Its coefficient norm is $O(pH^2)$, so $\int\log^+(1/|J|)\,d\mu=O(L)$. Integrating (3) and the elementary upper triangle bound gives $m(U)=n\int\log^+|G|\,d\mu+O(L)$.

At a prime $q$ use the Gauss norm, and write $T=\max(1,\|G\|_q)$. Derivation is norm-nonincreasing and the norm is multiplicative. Equation (2) and $X^n=U-G^nG'$ give
$$
    T^n\le\|U\|_q T^2\max(1,\|J\|_q^{-1}),\qquad \|U\|_q\le T^{n+1}.
$$
Here $\sum_q\log T=\log D$. Since $J$ has leading coefficient $2pa^2$, the sum of the positive logs of $\|J\|_q^{-1}$ is $O(L)$. The global univariate Mahler formula therefore gives, with geometric multiplicities,
$$
                      \sum_{U(s)=0}h(s)=nM+O(L).                        \tag{4}
$$

At $sy\ne0$, $t=s/y$ satisfies $t^n=-G'(s)$. Hence $|h(s)-h(y)|\le h(t)\le(h(s)+O(\log(2H)))/n$. The same argument gives individual bounds: $s$ solves $tG(X)-X=0$, a nonzero quadratic. The local root-height bound (or the sum of root heights over its base field) gives $h(s)\le h(t)+O(\log(2H))$. Thus $h(t)\ll \log(2H)/n$ and $h(s),h(y)\ll\log(2H)$. In particular the normalized log field discriminant of $K=\mathbb Q(s)$ is $O(L)$. To see this, apply the relative generator bound $\Delta_{k(u)}\le\Delta_k+2([k(u):k]-1)h(u)+\log[k(u):k]$ first to $t$ over $\mathbb Q$, then to $s$ over $\mathbb Q(t)$. The degrees are at most $2p-1$ and two, respectively. Here $\Delta_k=\log|\operatorname{Disc} k|/[k:\mathbb Q]$. [Silverman, Theorem 2](https://doi.org/10.1215/S0012-7094-84-05118-4)

We can remove the roots with $syJ(s)V(s)=0$ at total cost $O(\log(2H))$ from (4) and from the corresponding sum of $h(y)$. Indeed if $y=0$ then $s=0$ and both heights vanish. At $y\ne0$, a root of multiplicity $l$ in $U$ has multiplicity at least $l-1$ in $J$ by (2). Thus all excluded roots of the bounded-degree controls have bounded total multiplicity; at $s=0$ its $y$ is a rational coefficient. Elsewhere use the individual height bounds. The retained set $S$ consists of simple roots. Summing the difference $h(s)-h(y)$ above and using (4) costs $O(\log(2H))$. Finally $|h(w)-nh(y)|\le h(V(s))\ll\log(2H)$ on $S$, so
$$
                     \sum_{s\in S} h(w)=n^2M+O(pL).                     \tag{5}
$$

## Counting discriminant contributions in the fields of the Fermat points

Fix a retained critical orbit, write $K=\mathbb Q(s)$, $d=[K:\mathbb Q]$ and $\lambda_v=\log Nv/d$ at finite places of $K$. For $w\ne1$ let $T_1(w)$ count $\sum_{\operatorname{ord}_v(w-1)=1}\lambda_v$. Write $R_w=\sum_{\operatorname{ord}_v w\ne0}\lambda_v$. The critical identity $w=y^n V(s)$ gives $R_w\le2h(y)+2h(V(s))\ll\log(2H)$. The support of the radical at $w$ lies in the support of $w$ and the positive zeros of $w-1$. Twice the count of the positive support of $w-1$ minus its count with multiplicity is at most $T_1(w)$. The multiplicity count is at most $h(w-1)\le h(w)+\log2$. Thus the stated input $h(w)\le A_t\operatorname{rad}(w)+B_t\Delta_K+C_t(1+\log d)^{E_t}$ implies
$$
 T_1(w)\ge(2/A_t-1)h(w)-2 R_w-\log2-
              (2/A_t)\big(B_t\Delta_K+C_t(1+\log d)^{E_t}\big).          \tag{6}
$$
A retained $w=1$ contributes zero height and can be skipped.

Discard the places over $2pAD$ (using absolute values) and the places with $\operatorname{ord}_v J(s)\ne0$. Their normalized count per geometric critical point is $O(L)$ since $h(J(s))\ll L$. At any remaining positive place $s$ is integral, as $U$ has unit leading coefficient $2a^2$. If $y$ vanished in the residue field then $s$ would vanish there as well, contrary to $w\equiv1$. By (2) a unit $J(s)$ implies that $s U'(s)$ is a unit. The residue root of $U$ is therefore simple. It lifts uniquely to its unramified field of residue degree $f_v$, and $K_v=\mathbb Q_q(s)$ is that field. In the parameter $T=X-s$, the section has constant term $w-1$, zero linear coefficient and unit quadratic coefficient $p U'(s)/2$. When the critical value has valuation one, Hensel preparation gives an Eisenstein quadratic in this disk. The coordinates are exactly $X,G(X)$, and the residue of $X$ generates the unramified residue field, so the actual point field has tame contribution $f_v\log q$ to its discriminant. Unique lifting of each simple critical residue prevents double counting, even between distinct global orbits. Other repeated roots elsewhere have no effect in this disk. [Local field argument and Lean checks](finite-threshold.md#the-local-ring-of-the-point-itself)

Multiply (6) by the orbit degree $d$ and sum once per orbit. The geometric sum in (5) has precisely these weights. We obtain
$$
 \mathcal D\ge (2/A_t-1)n^2M-
 O\!\left(p\big[(1+B_t)L+C_t(1+\log(2p))^{E_t}\big]\right).              \tag{7}
$$
The constant is absolute for $1\le A_t\le2$. For $M>0$, $\log(2H)=O(M)$ uniformly. Indeed the univariate coefficient bound gives $H\le4e^M$, and only finitely many primitive quadratics can have $0<M\le1$. With $A_t=1+1/(t+1)$, fixed $t$ followed by $t\to\infty$ gives lower coefficient one. With the [supplied explicit coefficients](../../uniform-fermat/lean/UniformFermat/Input.lean), take $t=\lfloor\log\log p/2^{18}\rfloor$ for large $p$. Then $B_t,E_t\ll(\log p)^{1/32}$ and $\log C_t\ll(\log p)^{1/4}$. The degree term in brackets is $p^{o(1)}$, and the error from $2/A_t-1$ is $O(1/\log\log p)$.

## A determinant upper bound that retains complement size

Take any nonempty Galois-stable set of $d$ distinct section roots, with product of field rings of integers $\mathcal O$. Let $A_S$ be the sum of their heights $\eta=h([1:x:y])$, and set $k=\lfloor d/2\rfloor$. Use the $N$ monomials $X^iY^j$ with $i+j\le k$ and $i+2j<d$. For even $d$ this removes just $Y^k$ from the total-degree simplex. For odd $d$ the entire simplex is allowed. After substitution $Y=G(X)$, the monomials with $i=0,1$ have distinct leading degrees $0$ through $d-1$, so the evaluation matrix has rank $d$.

The integral kernel has a basis consisting of all the allowed monomial multiples of the primitive relation $DY-AX^2-BX-C$. Indeed substitution has degree below $d$, hence vanishing on the set implies identical vanishing. Gauss's lemma gives integral divisibility. Both total degree and the weighted degree for weights $(1,2)$ add in a product, giving the exact bounds on the multiplier. The other $N-d$ monomials are precisely the leading $X^2$ multiples. Gram–Schmidt in increasing lexicographic monomial order gives a residual equal to the relation times a polynomial with leading coefficient one at each step. Iterated Jensen gives nonnegative Mahler measure for this multiplier. Parseval and Jensen give a coefficient-vector norm at least $e^M$ for each residual.

To include all denominators, let $\Lambda$ be the integer span of the evaluations and let $\mathfrak a=(1,x,y)\mathcal O$ in the product algebra. The inclusion $\Lambda\subseteq\mathfrak a^k$ gives $|\operatorname{disc}\Lambda|\ge |\operatorname{Disc}\mathcal O|\,|N\mathfrak a|^{2k}$. The kernel of the integral evaluation map is primitive. Completing its basis unimodularly by lifts of a basis of $\Lambda$ gives $\det(EE^*)=|\operatorname{disc}\Lambda|$ times the squared kernel covolume, for the complex evaluation matrix $E$. This follows by the Gram determinant on the kernel and its orthogonal complement, or Cauchy–Binet. Each row of $E$ has norm at most $\sqrt N\max(1,|x|,|y|)^k$. The ideal norm supplies exactly the finite-place part of $A_S$. Therefore
$$
 0\le\log|\operatorname{Disc}\mathcal O|
  \le 2k A_S-2(N-d)M+d\log N
  \le d(A_S-dM/4)+d(M+\log N).                                         \tag{8}
$$
Indeed $N=\binom{k+2}{2}-\mathbf1_{2\mid d}$ gives $2(N-d)\ge d^2/4-d$. In particular $A_S-dM/4\ge-M-\log N$ for every block of roots, regardless of the number of its rational factors.

The [tangency bound](graph-tangencies.md) leaves at most two distinct repeated roots for $p\ge29$. At each, $G(x)\ne0$ and (2) bounds the multiplicity in $U$ by $1+\deg J\le4$. Thus the degree $D_s$ of the squarefree part of $F$ is $2p-O(1)$. The sum of all projective heights is at most $pM+\log12$: at infinity $|F(z)|\le3\max(1,|G(z)|)^p$ on the circle, and at finite places $\|F\|_q\le\max(1,\|G\|_q)^p$. Use the global Mahler formula and $\eta\le h(x)+(\log2)/p$.

For a partition into two nonempty rational blocks of degrees $d\le l$, apply (8) to both. Write $W_i=A_i-d_iM/4$. Their sum is at most $pM-D_sM/4+\log12=pM/2+O(1+M)$. The smaller block has $W_1\ge-M-O(\log p)$. Hence $d W_1+l W_2\le l(W_1+W_2)+O(p(M+\log p))$ and
$$
             \mathcal D\le \frac{l}{2p}\,p^2M+O(p(M+\log p)).            \tag{9}
$$
The one-block bound follows directly from (8) with $l=D_s$. Besides giving the upper half of the discriminant estimate, (9) forces the smaller degree in *every* cut to be $O(p/\log\log p)$ under (7). If no factor exceeded half the degree, all would satisfy this bound $B=o(p)$, and accumulating whole factors until their sum first exceeded $B$ would give a cut in $(B,2B]$, a contradiction for large $p$. Thus the largest factor is unique and has the claimed degree. At integral coefficients with $a=\pm1$ and squarefree $F$, the [Smith comparison](../mirimanoff/line-index.md#a-bounded-degree-test-for-the-exceptional-primes-of-a-moving-graph) now also gives $\sum_i\log\operatorname{sf}(u_i)=p^2M+O(p^2M/\log\log p)$. A negative unit leading coefficient can be removed by scaling the section by $-1$; the local proof of the comparison is identical.

## Identifying the remaining points

For a non-torsion orbit, $\eta$ is bounded away from zero uniformly over these graphs. At large orbit degree, (8) gives $\eta\ge M/4-(M+\log N)/d$ and $M$ has the positive gap above. At bounded degree use Northcott and the fact that height zero on the torus means both coordinates are roots of unity. For large $p$, $h(x)\ge\eta-(\log2)/p$ also has a fixed positive lower bound. Use the all-fields inequality at $x^p$ with any one fixed slope and finite coefficients. The radical is at most $2h(x)+2h(y)$, and $\mathbb Q(x)$ is the point field. Its normalized log discriminant is at most $2(d-1)h(x)+\log d$ by the generator bound. If $d=o(p)$, the right side divided by $p h(x)$ tends to zero uniformly, since the degree error is a fixed power of $1+\log d$. The left side divided by the same expression is one. Therefore the entire complementary degree consists of torsion points and cusps. A large orbit of torus torsion is excluded directly by (8) with $A_S=0$.

When $M>0$, a torus torsion point on the graph has $x$ of degree at most four. Indeed it is a zero of $X^2(G(X)G(1/X)-1)$, a nonzero polynomial of degree at most four. If it vanished identically, $G$ would be a unit in the Laurent polynomial ring, hence $aX^2$ with $a=\pm1$. Conversely these two graphs have $M=0$. For a torsion solution, $x^p$ and $y^p$ are conjugate primitive sixth roots since they have modulus one and sum to one. If either coordinate has order divisible by $p$, its field has degree at least $p-1$, impossible here. Thus the only torus torsion possibilities are $x^2-x+1=0$, $y=1-x$. Both occur just when $b=-a-1,c=a+1$. At these points $G'=a(2x-1)-1$ has real part $-1$. The required Fermat tangent slope $-(x/y)^{p-1}$ is either $-1$ or has real part $1/2$. In the former case $a(2x-1)\ne0$. Thus both are simple. At $x=0$ and $x=1$ the cusp contributions are those in (1); if $y=0$ a primitive $p$th root $x$ cannot satisfy the rational quadratic. This accounts for the entire intersection, and an orbit of degree greater than $p$ has multiplicity one.

For completeness, $M=0$ implies $D=1$ and $|G|\le1$ on the unit circle. Parseval gives $a^2+b^2+c^2\le1$, so the two exceptions are exactly $G=\pm X^2$. For $-X^2$ all roots satisfy $(x^p)^2-x^p+1=0$ and are torsion. For $X^2$ there is exactly one degree-$2p$ point unconditionally. Take $x^p=(\sqrt5-1)/2$ and $k=\mathbb Q(\sqrt5)$. This unit is not a $p$th power in $k$: its inverse is $\phi=(1+\sqrt5)/2$ and there is no unit strictly between $1$ and $\phi$ in the positive real embedding. Its trace would be in $(0,1)$ for norm $-1$ or $(2,\sqrt5)$ for norm $1$. If $[k(x):k]<p$, taking the norm of $x^p$ gives a $p$th power of the unit raised to an exponent coprime to $p$, a contradiction. The resulting $2p$ conjugates exhaust the section.

## A family where the conclusion holds for every prime

For every integer $a\notin\{0,-1\}$ and every prime $p\ge11$, the graph $y=ax^2$ has a single closed point, of degree exactly $2p$, unconditionally. For $a=-1$ all points are torsion as above. The reciprocal polynomial of the section, up to sign, is $Z^{2p}-Z^p-a^p$. Its quadratic in $Z^p$ is irreducible. If $a<0$ the discriminant $1+4a^p$ is negative. If $a>0$ and the discriminant were square, one would have $a^p=k(k+1)$ with $k\ge1$. Coprimality would make both consecutive positive integers $p$th powers, which is impossible.

Let $u,\bar u$ be the two roots of $T^2-T-a^p$ in the quadratic field $k$. If $Z^p=u$ had degree less than $p$ over $k$, the norm argument would give $u=v^p$ for $v\in k$. Then $v$ and $\bar v$ are integral and satisfy $v^p+\bar v^p=1$, $v\bar v=-a$. Put $s=v+\bar v\in\mathbb Z$. For odd $p$ the trace $v^p+\bar v^p$ is divisible by $s$ in $\mathbb Z$: the polynomial quotient by $v+\bar v$ is symmetric and integral. Reduction modulo $p$ gives $s^p\equiv1\pmod p$, so $s=1$. The element $v$ is now on the distinguished line and has degree at most two. For a self-contained last step, the trace polynomial $L_p(1,t)$ with roots of sum one and product $t$ satisfies $L_p(1,t)\equiv1\pmod p$ coefficientwise by Frobenius (substitute $t=X(1-X)$, an injective substitution). Its linear coefficient is $-p$ by the recurrence $L_0=2,L_1=1,L_j=L_{j-1}-tL_{j-2}$. Thus $(L_p(1,t)-1)/(pt)$ is an integer polynomial of constant coefficient $-1$. Its integer root $t=-a$ must be $\pm1$. For $a=1$, $L_p(1,-1)>1$ from the positive recurrence. This leaves only the torsion case $a=-1$ and proves the claim. For the larger trinomial family compare [Harrington and Jones](https://arxiv.org/abs/2603.06432).

## Reproducing the checks

Run `python check_quadratic_graphs.py` with python-flint for the six exponent-29 residual degrees and four critical-height enclosures. From the pinned environment in `../thirteen/lean` run `lake env lean ../../conic-exclusion/GraphDiscriminant.lean`. Lean checks the simple-place count and the two-block upper estimate. The [finite fractional critical-value bound](contact-discriminant.md#fractional-critical-coordinates-and-values) is now checked in Lean for the actual graph and its canonical critical fields. The uniform asymptotic discriminant theorem above is a paper proof draft. The [degree gaps at the exponent prime](conic-degree-gap.md) give independent local tests for moving conics.
