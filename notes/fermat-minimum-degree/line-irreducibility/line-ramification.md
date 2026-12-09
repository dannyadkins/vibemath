# The actual field discriminants on a rational Fermat line

Let $p\ge5$ be prime, $n=p-1$, and $a,b,c$ nonzero primitive integers. Intersect $aX+bY=cZ$ with $X^p+Y^p=Z^p$ over $\mathbb Q$. Write $D$ for the product of the absolute discriminants of the residue fields, once per distinct closed point. The following unconditional formulas compute $v_q(D)$ at **every** rational prime $q\nmid 2pn$, even when the affine equation loses degree on reduction or several critical places lie above the same $q$.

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

### A check where the norm loses two ramified places

On $X+Y=5Z$ at $p=11,q=31$, the four critical residue ratios $2,16,23,27$ have orders $2,2,1,1$. They give a total field-discriminant exponent two. The affine polynomial discriminant has exponent six, and the norm of the critical product has even valuation. At $p=29$ on $X+Y=3Z$, the two rational critical disks at 13 contribute two, while the full field-discriminant exponent is four. The remaining contribution requires nonrational residues. These examples test the multiplicities in the [critical-field lower bound](../conic-exclusion/critical-interpolation.md#local-counting-without-a-leading-coefficient-exclusion) on lines. Moving conics still require the separate global height and discriminant arguments.

Run `gp -fq -s 120M line_ramification.gp`. The [certificate](line_ramification.gp) compares the prediction with PARI maximal-order discriminants of the actual rational factors for 1300 section-prime pairs and additional tests, including equality cases with critical valuations zero through three.
