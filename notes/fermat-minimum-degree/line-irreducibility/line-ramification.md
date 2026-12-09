# The actual field discriminants on a rational Fermat line

Let $p\ge5$ be prime, $n=p-1$, and $a,b,c$ nonzero primitive integers. Intersect $aX+bY=cZ$ with $X^p+Y^p=Z^p$ over $\mathbb Q$. Write $D$ for the product of the absolute discriminants of the residue fields, once per distinct closed point. The following unconditional formulas compute $v_q(D)$ at the exponent prime $q=p$ and at **every** rational prime $q\nmid 2pn$, even when the affine equation loses degree on reduction or several critical places lie above the same $q$.

### Unit coefficients

Suppose $q\nmid abc$. In the étale $\mathbb Q_q$-algebra cut out by $bt^n=a$, all factors $K$ are unramified. For each factor take its root $t$, residue degree $f_K$, and $V=b(at+b)^n-c^p$. Then
$$
 v_q(D)=\sum_{K:\,V\ne0} f_K\,\big(v_K(V)\bmod2\big).
$$
Take $v_K(q)=1$. In particular the parity must be taken **before** multiplying norms from different places.

In the coordinate $x=X/Z$ the section is $b^p x^p+(c-ax)^p-b^p$. Its critical ratio $t=x/y$ solves $bt^n=a$. On the special fiber a root with $x=0$ or $y=0$ is simple by differentiation. If there is a root at infinity, the coefficient of the linear term in the reciprocal chart is $pc(-a)^{p-1}$, a unit, so it too is simple. The remaining critical ratios are distinct over the algebraic residue field. The value $at+b=0$ in that field cannot contribute since then $V=-c^p$ modulo $q$. Otherwise $x=ct/(at+b)$, $y=c/(at+b)$, and the value of $x^p+y^p$ is $c^p/(b(at+b)^n)$. The Jacobian of this parameter change is a unit. The derivative of $bt^n-a$ is a unit, giving exactly double contact on reduction at a coincident critical value.

Over the unramified ring of this residue pair the Fermat function has the form $w_0-1+T^2u(T)$ with $u(0)$ a unit and $v_K(w_0-1)=v_K(V)$. The change $S=T\sqrt{u(T)/u(0)}$ is invertible in its residue disk. Hence an odd valuation gives a single tame quadratic local factor with different exponent one. An even finite valuation gives only unramified factors. If $V=0$ in characteristic zero the double point itself has unramified residue field, and is counted once. The original coordinates recover the unramified base by their residue ratio $t$ and the unique lift of $bt^n=a$. All other special-fiber points are simple. This proves the equality for the actual fields, including the Frobenius multiplicity at a nonrational residue.

### Coefficient primes

If exactly two coefficients vanish on reduction, the reduced line is a coordinate axis and its $p$ intersections are distinct. The exponent is zero. If exactly one vanishes, permute the signed coordinates $(X,Y,-Z)$ to arrange $q\mid a$. Put $s=v_q(a)>0$, $k=v_q(c^p-b^p)$, allowing $k=\infty$.

* If $nk<ps$, the exponent is $p-\gcd(p,k)$, including $k=0$.
* If $nk>ps$, the exponent is $n-\gcd(n,s)$.
* If $nk=ps$, write $s=nh$, $k=ph$. Scale $x=q^hT$ and divide the section polynomial by $q^{ph}$ to give $g(T)$. Its leading coefficient is a unit and its reduction is $A T^p+B T+C$ with $ABC\ne0$. If the reduction has no multiple root, the exponent is zero. Otherwise the exponent is $v_q(\operatorname{disc}(g))\bmod2$.

For the strict cases the lower Newton polygon uses $(0,k),(1,s),(p,0)$. Intermediate coefficients of index $i$ have valuation at least $is$. In the first case all $p$ roots have slope magnitude $k/p$. In the second case there is one rational root and $n$ roots with slope magnitude $s/n$; when $k=\infty$ the rational root is zero. On a long segment the initial binomial is separable after scaling over the maximal unramified field and a uniformizer root of degree equal to the reduced slope denominator $e$. All those roots lift by Hensel, and the valuation of the root forces ramification index exactly $e$. A segment of length $l$ therefore contributes $l(1-1/e)$ to the tame discriminant exponent. For $k=0$ the reduction is already separable.

In the equality case any repeated residue is $-pC/((p-1)B)$ by eliminating $T^p$ against $Tg'$. It is rational, nonzero and exactly double, since $q\nmid p(p-1)$. The derivative lifts uniquely there. The valuation of the critical value equals $v_q(\operatorname{disc}(g))$: in the resultant with $g'$ all other derivative roots give units, and its leading coefficients are units. The same quadratic-disk argument finishes. There is no characteristic-zero tangency here, since the [rational tangent classification](bitangent-degrees.md) leaves only the cusp tangents and the distinguished line, none with this coefficient pattern. Equivalently a multiple rational critical lift in characteristic zero would put this rational line on the dual curve.

### The exponent prime in the ordinary and distinguished reductions

At $q=p$ there is an exact formula in every rational reduction class of the dual plane except the three tangent lines at the rational cusps. In particular it covers **every** line with $a,b,c$ units at $p$.

First suppose $(a:b:c)\ne(1:1:1)$ on reduction. Permute the three signed homogeneous coordinates so that $b$ and $a-b$ are units. Put $\lambda=a/b$, $\gamma=c/b$, and $g(X)=X^p+(\gamma-\lambda X)^p-1$. Let $r$ be any integral lift of $(\gamma-1)/(\lambda-1)$ modulo $p$. The leading coefficient of $g$ is a unit and its reduction is a constant times $(X-r)^p$. Also
$$
          g'(r)/p\equiv r^{p-1}-\lambda(1-r)^{p-1}\pmod p.
$$
This is a unit: for $r\ne0,1$ its residue is $1-\lambda$, for $r=1$ it is one, and for $r=0$ it is $-\lambda$. The last can vanish only at $(a:b:c)=(0:1:1)$ on reduction, one of the three excluded cusp tangents before permutation. Then the exact possibilities are
$$
\begin{array}{c|c|c}
 &\text{local factor degrees}&v_p(D)\\ \hline
 v_p(g(r))=1 & p &p\\
 v_p(g(r))\ge2\text{ (including zero value)} & 1,\ p-1 &p-2 .
\end{array}
$$
The test is independent of the chosen lift of $r$ modulo $p$. In the first case the translate is Eisenstein, its root is a uniformizer and its derivative has local valuation $p$. The derivative of the monic polynomial generates the different since an Eisenstein root generates the integer ring over $\mathbb Z_p$. In the second case all intermediate coefficients of the translate are divisible by $p$ and its linear coefficient has valuation one. The Newton polygon has one rational root and a segment of length $p-1$ and height one. That segment is a single totally tamely ramified factor of degree $p-1$. These degrees preclude every global factor degree from 2 through $p-2$.

Now suppose $a\equiv b\equiv c\ne0\pmod p$. Divide $g$ by $p$ to obtain an integral polynomial $G$. Coefficientwise, $(\gamma-\lambda X)^p\equiv(1-X)^p\bmod p^2$. Thus $G$ reduces to the negative finite logarithm $-\sum_{j=1}^{p-1}X^j/j$ on every such line, independently of its coefficient height. The homogenized degree-$p$ reduction has a simple point at infinity since this affine polynomial has degree exactly $p-1$. All its multiple residues are rational double roots, by the [derivative computation](bitangent-degrees.md#how-many-translates-of-a-point-on-the-distinguished-line). Write $S$ for these residues. For each $r\in S$, let $z_r$ be the unique $p$-adic lift with $G'(z_r)=0$ and $z_r\equiv r\bmod p$. Then
$$
               v_p(D)=\sum_{r\in S:\,G(z_r)\ne0}
                            \big(v_p(G(z_r))\bmod2\big).
$$
The second derivative is a unit there, so the same integral quadratic change of parameter proves the equality. All other residues are simple. In particular $v_p(D)\le |S|=O(p^{2/3})$ uniformly in all three coefficients in this reduction class. The sum of the degrees of all closed points whose fields have nontrivial intersection with $\mathbb Q(\mu_p)$ is at most $2|S|$: every prime above $p$ on such a point must ramify. The intersection is at most quadratic. At $p=29$ the finite logarithm has **no multiple roots**, so every point field on every rational line in this entire reduction class is unramified at 29. [Mit'kin–Heath-Brown bound, Lemma 4](https://ora.ox.ac.uk/objects/uuid%3A455db511-6d3c-433c-b391-7b7dc22b723c/files/m73afbaf3523093bee3f76580d0c32d24)

More precisely at 29 the reduced residue degrees, with multiplicity one each, are $1,1,1,2,8,8,8$, including infinity. Thus a rational factor on a line in this reduction class cannot have degree $6,7,14,15,22$ or $23$. Together with the ordinary case, any rational line giving one of those degrees at 29 must reduce to one of the three cusp tangents.

### The exponent prime in the three cusp tangent reductions

Permute the signed coordinates to arrange $\lambda=a/b\equiv0$, $\gamma=c/b\equiv1\pmod p$. Both are nonzero. Use the same $g=X^p+(\gamma-\lambda X)^p-1$, now with unit leading coefficient and sole residue root zero. Set $n=p-1$, $s=v_p(\lambda)>0$, $k=v_p(\gamma^p-1)\ge2$, allowing $k=\infty$. The intermediate index-$i$ coefficient has valuation exactly $1+is$ for $1\le i\le p-1$.

* If $nk>p(1+s)$, including $k=\infty$, the exact field-discriminant exponent is $n-\gcd(n,1+s)$. There is one rational root. The long segment has length $n$ and slope magnitude $(1+s)/n$; its reduced initial binomial is separable since $p\nmid n$. Its tame ramification index and discriminant contribution follow as in the coefficient-prime calculation above.
* If $nk=p(1+s)$, let $h=k/p$. After $X=p^h T$ and division by $p^k$, the reduction is $A T^p+B T+C$ with $AB\ne0$. Its derivative $B$ is a unit, so the exponent is zero.
* Suppose $nk<p(1+s)$ and $p\nmid k$. The exact exponent is $2p-1-\max(0,nk-ps)$. The single segment forces a totally ramified field of degree $p$. For a root $x$, the integers $x^j/p^{\lfloor jk/p\rfloor}$, $0\le j<p$, form an integral basis: the valuations of the terms have distinct fractional parts, and every element has an expansion in powers of $x$. Hence the local index has valuation $(p-1)(k-1)/2$. Since $g'(x)/p=x^n-\lambda(\gamma-\lambda x)^n$ and the two terms have distinct valuations, the polynomial-discriminant exponent is $p+\min(nk,ps)$. Subtract twice the index valuation.
* Suppose $nk<p(1+s)$ and $p\mid k$. Put $h=k/p$ and $G(T)=g(p^hT)/p^k$. This is integral with unit leading coefficient. Its reduction has just one root $t_0\in\mathbb F_p^\times$, of multiplicity $p$, and $s\ge nh$. We have
$$
          D(T)=G'(T)/p=T^n-(\lambda/p^{nh})(\gamma-\lambda p^hT)^n.
$$
If $D(t_0)$ is a unit, use any integral lift of $t_0$. The ordinary Eisenstein and tame alternatives give exponent $p$ if $v_p(G(t_0))=1$ and $p-2$ otherwise. If $D(t_0)$ is not a unit then $D$ reduces to $T^n-1$, with a simple root at $t_0$. Let $w$ be its unique lift with $D(w)=0$, and put $j=v_p(G(w))$. If $j=1$ the exponent is $p+1$. Indeed $G(w+Z)$ is Eisenstein; at its uniformizer the simple zero of $D$ gives different valuation $p+1$. If $2\le j<\infty$ the exponent is
$$
                          p-3+((j-1)\bmod2).
$$
The expansion about $w$ has vanishing linear term and quadratic coefficient of valuation one. Its Newton polygon has a length-$p-2$ segment of height one and a length-two segment of height $j-1$. Both residual binomials are separable after scaling, since $p\ge5$. The first segment contributes $p-3$ and the second contributes its indicated parity. If $G(w)=0$, the double point is rational over $\mathbb Q_p$ and the long segment alone contributes $p-3$.

These cases exhaust all lines with $abc\ne0$ at the exponent prime. The [PARI/GP checks](exponent_ramification.gp) compare 856 predicted values with actual $p$-maximal orders and test each of the four secondary critical orders $j=1,2,3,4$. Run `gp -fq -s 120M exponent_ramification.gp`.

### A check where the norm loses two ramified places

On $X+Y=5Z$ at $p=11,q=31$, the four critical residue ratios $2,16,23,27$ have orders $2,2,1,1$. They give a total field-discriminant exponent two. The affine polynomial discriminant has exponent six, and the norm of the critical product has even valuation. At $p=29$ on $X+Y=3Z$, the two rational critical disks at 13 contribute two, while the full field-discriminant exponent is four. The remaining contribution requires nonrational residues. These examples test the multiplicities in the [critical-field lower bound](../conic-exclusion/critical-interpolation.md#local-counting-without-a-leading-coefficient-exclusion) on lines. Moving conics still require the separate global height and discriminant arguments.

Run `gp -fq -s 120M line_ramification.gp`. The [certificate](line_ramification.gp) compares the prediction with PARI maximal-order discriminants of the actual rational factors for 1300 section-prime pairs and additional tests, including equality cases with critical valuations zero through three.
