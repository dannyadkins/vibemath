# Local factors on the Fermat line at primes dividing the critical order

Let $p\ge11$ be prime. Write $P=(X^p+(1-X)^p-1)/p$ and remove $X(X-1)(X^2-X+1)^b$ to obtain the monic residual polynomial $R$, with $b=1$ or $2$ according as $p=5$ or $1\bmod6$. This proof draft computes the pairs (ramification index, residue degree) and the exponent of the index of $\mathbb Z_q[X]/R$ in its normalization at **every** $q\mid6(p-1)$. Together with the [other primes](critical-index.md), these data give the field discriminant of the rational algebra at every prime by the discriminant-index identity. The factors describe the distinguished line only.

Write $n=p-1=q^a m$ with $q\nmid m$. Factor $R\bmod q$ for the simple residues. Each one lifts to an unramified factor of that degree. For the remaining computation take the Frobenius orbits of $z$ for which $z,t=1+z$ both belong to $\mu_m$ in the residue field. Write $f=[\mathbb F_q(z):\mathbb F_q]$. Lift $z,t$ to their $m$th roots of unity $\zeta,\eta$ in the unramified field of degree $f$. Put $c=\zeta/(1+\zeta)$, $w=(1+\zeta)^n$ and normalize $v(q)=1$. The transformation from $z$ to $\bar c$ is invertible, so the local point field contains this unramified field. Distinct disks have unit pairwise root differences. In computing indices one can base change unramifiedly to split the residue orbits, calculate per geometric disk and multiply by $f$. Normalization commutes with this base change, since the integer rings become products of unramified extensions of discrete valuation rings.

## The Newton polygon

One has $P(c)=(w^{-1}-1)/p$, $P'(c)=0$. For $2\le j\le p$ use the coefficient
$$
 [T^j]P(c+T)=
 \frac{n}{j(j-1)}\binom{n-1}{j-2}
 (1-c)^{p-j}\big(\zeta^{1-j}+(-1)^j\big).
$$
This follows by binomial expansion and $\zeta^n=1$. At all $j\le q^a+1$ with $j\ge2$ the binomial is a unit, by the base-$q$ digits of $n-1$. Define
$$
 B_0=2,\qquad B_i=q^i+\mathbf1_{f\mid i}\quad(1\le i\le a).
$$
The coefficient at $B_i$ has valuation $a-i$. Indeed at $j=q^i$ the last factor vanishes modulo $q$ precisely if $z^{q^i}=z$. At $j=q^i+1$ it is a unit since $z\ne-1$ (and $z\ne1$ in characteristic two). Before $q^i$ the denominator has valuation at most $i-1$ for $2\le j<q^i$, so the first attainment of level $a-i$ is at $B_i$. In particular the multiplicity of the residue root of $P$ is $B_a$ when $a>0$. All other repeated residues must come from these centers: $P'=X^n-(1-X)^n$, the residue critical ratio belongs to $\mu_m$, and $P(\bar c)=0$ requires $(1+z)^m=1$, since $q\ne p$. The two linear cusp factors are simple.

A segment of width $L_i=B_i-B_{i-1}$ and height one gives one totally ramified factor of that degree over the unramified base. Its translated root $T$ has valuation $1/L_i$, hence generates the integer ring as a uniformizer. For two distinct slopes, each difference of roots has valuation the smaller of the two root valuations. Thus the contribution to the order index of the resultant of layer $i$ with all deeper roots equals the number of those deeper roots. Removed standard roots are omitted throughout. This gives the following rules, with inner slopes and tied slopes treated explicitly below.

## Odd primes

For $q\ge5$ dividing $n$, the point at abscissa two has ordinate $a$. At a nonstandard center put $s=v(1+\zeta-\eta)\ge1$. Since $m$ is a unit and $q$ is odd, $v(w-1)=a+s$. The initial segment from $(0,a+s)$ to $(2,a)$ gives the inner quadratic. Its per-disk index is $\lfloor s/2\rfloor$. For odd $s$ it is ramified. For even $s$ it splits or stays unramified quadratic according to the square class of
$$
            2\zeta\,\frac{(1+\zeta)^m-1}{pm q^s}\pmod q .
$$
Indeed after scaling $T$ to valuation $s/2$ the two initial terms give a separable quadratic over the algebraic closure of the residue field (use $\sqrt q$ to allow half-integral scalings). The root difference has valuation $s/2$. The unit in the quadratic test is the residue of $-2P(c)/(q^sP''(c))$ up to the square $(1+\zeta)^2$, since $P''(c)=n(1+\zeta)^2/(\zeta w)$. The unit parts of $(w-1)/n$ and $((1+\zeta)^m-1)/m$ agree at this precision by the binomial formula. The discriminant-index identity gives the index above; an odd-depth ramified quadratic is tame.

At the two standard centers, when present, $z^2+z+1=0$ and $1+\zeta=\eta$ exactly. The double root at $c$ is removed. At either kind of center take all outer layers $1\le i\le a$, adding $(L_i,f)$ to the list and $f(B_{i-1}-r)$ to the index, where $r=2$ at a standard center and $r=0$ otherwise. The slopes after the initial segment are strictly increasing because the widths strictly increase and $L_1\ge3$.

At $q=3$, the unique rational candidate $z=1$ is the residue of the standard pair. For $a=0$ the pair exhausts the double residue and is removed. For $a>0$ it consists of the two standard roots each occurring twice in $P$, at distance of valuation $1/2$ from $c=1/2$. The segment of width four has slope $-1/2$: $v(P(c))=a+1$ by lifting $2^n-1$, and the coefficient of $T^4$ has valuation $a-1$. Remove all four roots here. Start the outer layers at $i=2$ with $r=4$.

At any other ternary center $f>1$ and $s=1$. Otherwise $1+\zeta\equiv\eta\bmod9$ and its Frobenius conjugate give $(1+\zeta)^3-(1+\zeta^3)\equiv0\bmod9$. Dividing by three gives $z(z+1)=0$, impossible. When $a=0$ the ordinary odd quadratic rule applies. When $a>0$, the initial segment is $(0,a+1)$ to $(3,a-1)$, producing one cubic $(3,f)$ with a root $T$ of valuation $2/3$. Its integer ring has basis $1,T,T^2/3$ over the unramified base: these basis values have distinct valuations modulo $\mathbb Z$, all in $[0,1)$. The index contribution is $f$. Start the outer layers at $i=2$ with $r=0$.

## The binary disks

Here $a\ge1$, $f\ge2$, and $f=2$ is precisely the standard orbit. For $f>2$ all four differences $1+\epsilon\zeta+\nu\eta$ with $\epsilon,\nu=\pm1$ have valuation one. If one were zero modulo four, squaring $1+\epsilon\zeta$ and subtracting the Frobenius conjugate of the original relation gives after division by two
$$
 z+\tfrac{1-\epsilon}{2}z^2-\tfrac{1+\nu}{2}t^2=0
 \quad\text{in characteristic two}.
$$
The four sign choices force $z=0$, $z=1$, or $z^2+z+1=0$. This proves the assertion. Factoring $(1+\zeta)^n-1$ using its odd-order part and then successive differences of squares gives $v(P(c))=a+1$. Indeed the two factors of the first difference of squares have valuation one by the four-sign test and oddness of $m$; each later plus factor has valuation one. The same argument holds at $c_-=-\zeta/(1-\zeta)$.

For $f>2$ the inner segment runs from $(0,a+1)$ to $(2,a-1)$. Put
$$
 H(U)=2^{-a-1}P(c+2U).
$$
This is integral with reduction $A+BU^2$, $AB\ne0$. The coefficient formula bounds terms with $j\ge3$ by $v([T^j]P)\ge a-v_2(j(j-1))$, and $j-v_2(j(j-1))\ge2$ there. Choose any lift $u$ of the unique root of the reduction. Neither $0$ nor $(c_--c)/2$ is that residue, since $H$ takes a unit value at both. If $x=c+2U$ in this residue and $h=(x/(1-x))/\zeta$, then $v(h-1)=v(h+1)=1$ by the unit denominators and the two excluded residues. Thus $v(h^n-1)=a+1$ by the same differences of squares. Consequently $v(H'(U))=1$ throughout this disk, also in ramified extensions.

If $v(H(u))=1$, the quadratic in $U-u$ is Eisenstein by its Newton polygon. Since $U-u$ generates the integer ring, changing its generator to $X=c+2U$ gives index exponent one per geometric center. Record $(2,f)$. If $4\mid H(u)$, the reduction of $H(u+2W)/4$ is a quadratic with unit linear term $H'(u)/2$ and leading coefficient $B$. It splits or is irreducible over $\mathbb F_{2^f}$; record $(1,f)$ twice or $(1,2f)$ respectively. In this chart the roots differ by a unit and $X=c+2u+4W$, giving index exponent two per geometric center. The calculator uses the absolute trace test for this separable quadratic. For either outcome take outer layers $i=2,\ldots,a$ with $r=0$. Their widths strictly increase for $f>2$.

For $f=2$ the double standard root is removed and the outer layers start at $i=2$ with $r=2$. Their only possible tie occurs for $a\ge3$ at $B_1=2,B_2=5,B_3=8$. The residual polynomial of this segment in $V=T^3/2$ is $1+V+V^2$. Indeed at $j=2,5,8$ the odd parts of the rational binomial coefficients reduce to one, and $c^{p-j}+(1-c)^{p-j}=1\bmod2$ since $p-j=2\bmod3$ and $\bar c,1-\bar c$ are the two cube roots. The other indices lie strictly above the slope. This quadratic has two distinct roots in $\mathbb F_4$. Each gives a degree-three factor: after adjoining $\rho^3=2$ and extending unramifiedly, $T=\rho W$ gives three distinct simple unit residues for each nonzero value of $W^3=V$. Each triple is invariant over the base because $T^3/2\bmod q$ is invariant within it. The valuation $1/3$ forces each triple to form a single orbit. Between the two triples all nine root differences have valuation $1/3$, giving index contribution three per center. This is exactly what the two successive terms $B_{i-1}-2$ in the index rule count, so the calculator can use the same loop.

## Certificates

[The calculator](order_primes.py) uses python-flint. Run it with the option `--gp gp` for independent local factorizations and maximal-order discriminants. At $(p,q)=(29,2)$ there are four factors with $(e,f)=(2,3)$ and index exponent 18. The inner dyadic quadratic realizes all three possibilities already at $p=29,31,43$. At $(73,2)$ the two tied layers of width three give two factors with $(e,f)=(3,2)$ in addition to six unramified degree-nine factors. At $(433,3)$ the index exponent is 90.

For one application take $p=271$. Helou's theorem makes any rational factor degree a multiple of six. At $2$ the degrees are six copies of 4 and thirty copies of 8. At $3$ they are $6,18,80,80,80$. A smaller rational factor must therefore have degree 24. At $5$ the list is $3,3,6,126,126$, which excludes 24. The polynomial is consequently irreducible. Ordinary modular factorization at these same primes still allows degree 12, while the local factorization at three eliminates it. Irreducibility at this exponent was already known; the example exhibits how the ramification calculation strengthens the test. [Helou's theorem and Tzermias's finite verification](https://doi.org/10.4153/CMB-2007-030-7)
