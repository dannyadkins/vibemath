# Dividing a Bernoulli polynomial to compute the arithmetic rows

**Research draft requiring review.** We compute the arithmetic values attached to the [Hecke rows](hecke.md), with no smallness hypothesis on the auxiliary prime other than $q<p$. This replaces the analytic regulator in every nonexceptional row (96) by a polynomial calculation in $\mathbb Z/p^2$ and linear algebra over $\mathbb F_p$. A cancellation simplifies both halves of the arithmetic matrix. The question of its rank over the whole range of exponents remains open.

## The arithmetic formula

Use the hypotheses of [(96)](lifted.md), $P=p-1=2g$, $n$ even with $8\le n\le p-3$ and $p\nmid B_n$. Write $d=n-2$, $m=P-d=2j$, $N=P+m=2t$. Index columns by $s=p-l$ for odd $l=3,5,\ldots,p-2$, so $s$ decreases. For even $r,s>m$ with $r+s=N$ take **alternating** unknowns $C_{rs}$. Use as independent variables the $C_{P-i,P-(d-i)}$ for $2\le i<d/2$ even. The coefficient of $Y_l$ in (96) is
$$
 \begin{cases}
 B_s\dfrac{B_{m-s}}{m-s}\left(\binom ms-1\right),&s<m,\\[4pt]
 B_m H_m,&s=m,\\[3pt]
 \dfrac{nm}{4}\,r!s!\,C_{rs},\qquad r=N-s,&s>m ,
 \end{cases}                                                                \tag{123}
$$
where $H_m=\sum_{i=1}^m1/i$. The last part is skew in $r,s$. The first two cases work also at $n=6$, when the only long pair has $r=s$.

For the system determining $C$, let $D_i=-2B_{2i}/(2i)!$ for $0\le i\le j$ and put
$$
    B(x,y)=\sum_{i=0}^{j} D_iD_{j-i} x^{2i}y^{m-2i},\qquad
    F(x,y)=(x^P-y^P)B(x,y).
$$
For an expression $f(x,y)$ write
$$
 \begin{aligned}
  \mathcal H_q f &=
      \sum_{\mathcal M_q} f(aX+cY,bX+eY)-f(qX,qY)-q f(X,Y),\\
  \mathcal H_1 f &=
     \tfrac12\sum_{\pm}\left(f(X,X\pm Y)-f(Y,X\pm Y)\right)-f(X,Y).
 \end{aligned}
$$
Here $q$ is prime, $q<p$, and $\mathcal M_q$ is the set in (119). The subscript one denotes the initial family. Define
$$
   J(x,y)=\sum_{\substack{r+s=N\\m<r,s<P\\r,s\ \mathrm{even}}} C_{rs}x^ry^s .
$$
Then for $q=1$ and the primes through $\lfloor(n+p+1)/12\rfloor$ use the equations
$$
      [X^{P-z}Y^{m+z}]\mathcal H_q J
       =-\frac{g}{2jt}\,[X^{P-z}Y^{m+z}]\,\frac{\mathcal H_q F}{p}
                               \pmod p,\qquad 2\le z<d/2,\ z\ \mathrm{even}.  \tag{124}
$$
The quotient on the right is coefficientwise integral at $p$. In forming $B$ one can even lift each product $D_iD_{j-i}$ arbitrarily from the prime field provided the lift is symmetric, as proved below. The left matrix is exactly the one with full column rank in [the Hecke theorem](hecke.md). Indeed power sums with weight $-h^z$ extract the coefficient at $P-z$ since $N+z<2P$. For $q=1$ this gives the first family of (102) by expanding the two differences. Thus (124) completely determines (123). The regulator comparison below supplies existence under the hypotheses of (96).

## Why division works

For the moment take the actual rational coefficients of $B$. One has
$$
          \sum_{(x,y)} v(x,y)\det(x,y)\frac{B(x,y)}{xy}=0                    \tag{125}
$$
where $(x,y)$ are the linear forms in $\mathcal H_q$, $v$ the indicated weights and $\det$ their oriented determinant. To see this use the bivariate exterior combination for (119), or for $\mathcal H_1$ the boundary at $D(U)/D(V)$ with $D(u)=2-u-u^{-1}$. The latter follows from
$(D(V)-D(U))^2=D(UV)D(U/V)$.
Applying $d\log\wedge d\log$ leaves only a constant multiple of $d\log U\wedge d\log V$ by the rational function identity. Put $U=\exp X,V=\exp Y$ formally. The log derivative of $D(\exp x)$ is $\coth(x/2)$, whose product with $x$ equals $-\sum_i D_i x^{2i}$. The homogeneous component of degree $m-2>0$ gives (125).

Modulo $p$ the polynomial $x^p y-xy^p$ is $\det(x,y)(X^pY-XY^p)$. Multiply (125) by $X^pY-XY^p$ after reduction to obtain $\mathcal H_q F=0\bmod p$. The divisibility still holds for arbitrary lifts. Changing lifts by $pB'$ changes the quotient modulo $p$ by the sum of the substitutions into $(x^P-y^P)B'$. For a mixed monomial of $B'$ this is $x^py-xy^p$ times a polynomial and cannot affect the middle coefficients in (124). For a symmetric change of the endpoints the same follows by subtracting a scalar multiple of the original $B$ if $D_j\ne0\bmod p$. In fact it holds independently of $D_j$. To see this, for $B'=x^m+y^m$ the rational sum on the left of (125) has no poles. Interior denominators cancel in adjacent pairs since the other linear forms are opposite on the ray. On the axes for $\mathcal H_q$ one can check directly at $X=0$ that the positive terms in the residue of $Y^{m-1}/X$ have total coefficient $q^m+q$ and the subtractions remove that coefficient. Exchange variables for the other axis. For $\mathcal H_1$ use the two signs at $X=\pm Y$ and the subtractions at both axes. Therefore again the result is divisible modulo $p$ by $X^pY-XY^p$, which proves the assertion on middle coefficients.

## Computing on an entire disk

Fix $h\in\mathbb F_p^\times$ and lift to a positive integer $H>1$. Use $U=u^H,V=u$ in the bivariate boundary, writing $D_a=D(u^a)$. The resulting sum of wedges $D_x\wedge D_y$ for $x=x(H,1),y=y(H,1)$ is a Steinberg boundary over $\mathbb Q(u)$. This follows from (119) since $u^H\wedge u=0$, and directly from the ratio for $\mathcal H_1$. At $u=\zeta$ a difficulty arises when an index is a multiple of $p$.

### Replacing the singular terms

Such terms occur in disjoint pairs
$$
        D_x\wedge D_y-D_x\wedge D_w,\qquad w=l x-y,\qquad
                     p\mid x,\quad p\nmid lyw .
$$
For $\mathcal H_q$ these are exactly the neighbors at an interior column, with $2\le l\le q$. Two adjacent indices cannot both vanish because the determinant is a unit. For $\mathcal H_1$ the pair has weight $1/2$, $x=H\pm1$, $y=1$ and $w=\pm H$ with the same choice of sign, $l=\pm1$. The boundaries before replacement use the actual integer indices.

Put $R=D_y/D_w$. Replace the pair by
$$
                 \left(\frac{D_x}{D_{lx}}\frac{D_w^2}{D_{w-y}}\right)
                              \wedge R .                                    \tag{126}
$$
Indeed $(1-R)^2=D_{lx}D_{w-y}/D_w^2$ and the difference is Steinberg. At $\zeta$ this new wedge is zero, agreeing with the dropping convention. The ratio $D_x/D_{lx}$ is regular there and equals $1/l^2$. More generally the rational functions now have no zero or pole in $|u-1|_p<1$ except possibly at $1$. For $D_a$ with $p\nmid a$ this follows from the roots of unity. For the ratio, the geometric sum $1+u^x+\cdots+u^{(l-1)x}$ for $l>0$ has unit value throughout the disk, and we may replace $l$ by $|l|$.

### Why the differential suffices

We give details to avoid a bound on the degrees of the intermediate rational functions in a presentation by symbols. Take any presentation over $\mathbb Q(u)$ of the modified boundary. Specialize by leading coefficients when necessary. At a degenerate symbol whose argument has value $0,1,\infty$, use zero for the dilogarithm. The boundary then specializes correctly, up to signs. The resulting global symbol sum at $\zeta$ represents the desired wedge for [(57)](full.md) with $\Gamma=0$.

Over an algebraic closure, up to constants, the Coleman dilogarithm of this presentation is a sum of those at affine arguments
$$
                         (u-\alpha)/(\beta-\alpha).
$$
Only pairs $\alpha,\beta$ from the finite divisors of the modified boundary are needed. This is the elementary reduction by the five-term relation, as in [Zagier, appendix on functional equations](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf#page=31). We recall the argument. For $f$ of degree at least two choose three points mapping to $0,1,\infty$ and let $M$ be the fractional linear function matching these images. The five-term relation with $f,M$ reduces the degree. Each of the other three ratios, formed from $f/M$, $(1-f)/(1-M)$ and $(1-1/f)/(1-1/M)$ up to inversion, cancels a common zero and pole of the two functions compared. For a fractional linear function use reflection and inversion if the value at infinity is $0,1,\infty$. Otherwise use the five-term relation against that constant value at infinity. The other three functions are fractional linear and take the value one at infinity. Finally the oriented coefficient of each affine argument is read off from the wedge of the two finite linear factors in its boundary, by reflection. Thus unwanted pairs cancel. The five-term and inversion identities hold for the modified Coleman dilogarithm, see [de Jeu, proof of Proposition 2.10](https://arxiv.org/pdf/2007.11014#page=14). This argument uses identities up to constants only for the analytic calculation, keeping the original global presentation for (57). It also applies at a specialization by approaching $u_0$ along $u_0+p^k$. Logs of nonzero rational functions along this sequence stay bounded for the branch $\log p=0$, so the small-argument expansion and reflection or inversion give limit zero for degenerate arguments.

For each remaining affine argument either both finite points lie outside the disk, or one equals $1$. In the first case the argument and complement each have constant absolute value and vary by relative amounts of absolute value less than one. In the second case one of them is small on the disk. Hence the dilogarithms expand throughout the punctured disk by power series and $\log(u-1)$, using the small-argument formula or integration on the corresponding residue disk. The differential is the antisymmetric expression on the logarithms of the modified wedges from [the annulus calculation](auxiliary.md#the-local-computation-without-the-individual-symbols). It determines the value up to a single constant. After integrating with rational $p$-adic coefficients this constant belongs to $\mathbb Q_p$, by evaluating at a rational point of the disk avoiding the finite exceptional set using the original presentation. It therefore drops out in character $m$. This proves that (13) with its valuation term can be used on the modified wedges even when their presentation has large degree.

## Collecting the regulator

Use $u=A(\sqrt T)$ with the [integral lift](weighted.md#choice-of-lifts), so $T=\pi^2$ at evaluation. For $p\nmid a$ write $\log D_a=\log T+L(a)$. In the notation of (13), where the constant log is divided by $p$, one has
$$
 \begin{aligned}
 L_0(a)&=D_0 Q(a),\qquad Q(a)=(a^P-1)/p\bmod p,\\
 L_i(a)&=-D_i a^{2i}/(2i),\qquad 0<i<g,\\
 L_{g+i}(a)&=D_i a^{2i}Q(a)+c_i a^{2i},\qquad 0\le i<g ,
 \end{aligned}
$$
modulo $p$ with $c_i$ independent of $a$. Here extend $D_i$ by its formula to $g-1$. The difference from the formula for $D_a/D_1$ follows by expanding
$$
       \log\frac{D_a}{-a^2 T}
       =2\log\frac{\log u}{\sqrt T}
             +\sum_{i>0}\frac{-D_i}{2i}\,a^{2i}(\log u)^{2i}.
$$
The first term has no positive coefficient below $g$ and none strictly between $g$ and $2g$. At $g$ use the difference from $a=1$ and absorb the common integral value into $c_0$. At $g+i$ for $i>0$ the coefficient of $a^{P+2i}$ before reduction is $D_i/p$ up to an integral term, as in (103).

In (13) applied to $D_x\wedge D_y$, after weighting over $h$, the $c_i$ terms and the separate term $[1,j-1]/j$ disappear. They are low exterior coordinates, including the valuation pair, and these vanish by the power sums. The argument applies after (126) because the second factor there has valuation and low log coordinates zero. The constant log and the high-low convolutions give the first sum of (103) with $X_i=x^{2i}$, $Y_i=y^{2i}$. The valuation contribution
$$
                (L_t(y)-L_t(x))(1/t-1/j)
$$
adds the endpoint at $i=j$. In detail, put $U_i(x)=D_i x^{2i}Q(x)$. For $0\le i<j$ the term in $U_i(x)$ has coefficient $g(j-i)L_{j-i}(y)/(jt)$, equal to $-gD_{j-i}y^{2(j-i)}/(2jt)$. At $i=j$ the coefficient is $g/(jt)$, again the same by $D_0=-2$. Subtract the opposite order. Thus the result, apart from the convolution with both indices below $g$ and sum $t$, is the weighted sum of
$$
         -\frac{g}{2jt} B(x,y)(Q(x)-Q(y))
                 =-\frac{g}{2jt}\frac{F(x,y)}p \pmod p                      \tag{127}
$$
for all terms with both indices units.

For (126) the ratio $D_x/D_{lx}$ has no positive log coefficients modulo $p$ through $t$. Indeed it is a unit series in $u^x-1$ with no linear term by inversion symmetry, and $u^x-1$ has order at least $p$ modulo $p$. The log in $T$ up to index $t<p$ has unit denominators. Its constant log pairs with a zero low coefficient of $R$. For $R$ all low coordinates vanish and the $U_i$ equal $D_i y^{2i}\delta$, with
$$
          \delta=Q(y)-Q(w)=-lx/(py)\bmod p .
$$
The first entry in (126) has low power coordinates $(2-2^{2i})y^{2i}$, including value one at zero. The expression replacing $B(x,y)(Q(x)-Q(y))$ in (127) is therefore
$$
     -\delta\, y^m \sum_{i=0}^j D_i D_{j-i}(2-2^{2(j-i)})
                =(m-1)D_0D_j\,\delta\,y^m .
$$
For the last equality use $A_0(v)=(v/2)\coth(v/2)$ and
$$
         A_0(v)(2A_0(v)-A_0(2v))
            = A_0(v)^2-v^2/4=A_0(v)-v A_0'(v).
$$
On the polynomial side $F(x,y)-F(x,w)$ is congruent modulo $p^2$ to
$-D_0D_j(y^N-w^N)$. Dividing this by $p$ gives the same answer since $N=m-1\bmod p$. Thus (127) extends to every singular pair when evaluated as a difference before division. This is why an arbitrary lift $H>1$ suffices even if several rays coincide modulo $p$.

The remaining convolution in (103) for $r+s=N$ has coefficient
$$
                -\frac{s-r}{2N}\frac{4B_r B_s}{rs\,r!s!}
$$
on the alternating coordinate $x^r y^s-x^s y^r$. There is no contribution from a replaced pair because $R$ has zero low coordinates. Subtract this expression from the regulator by defining
$$
             C_{rs}=t_{rs}+\frac{s-r}{2N}\frac{4B_r B_s}{rs\,r!s!}
$$
with $t_{rs}$ from (96). Applying the weights now gives exactly (124).

## Cancellation in the arithmetic equation

For $s>m$ use $m!K(r,s)=r!s!\bmod p$ by Wilson's theorem and the binomial definition of $K$. After the substitution in (96), the multiplier of $(B_r/r)(B_s/s)$ is
$$
            r+n\left(m/2-r-\frac{m(s-r)}{2N}\right)=0
$$
since $r+s=N=m-1$ and $m+n=1$ in the prime field. For $s<m$ put $r=m-s$. The binomial coefficient in [(47)](moments.md) is $\binom{p-s}{r}=\binom{m-1}{r}$ modulo $p$, as $r$ is even. The factor multiplying $B_r B_s/s$ becomes $1+m(\binom{m-1}{r}-1)/r=s(\binom ms-1)/r$. At $s=m$ use $H_{p-m}=H_{m-1}\bmod p$. This proves (123).

## Checks

Run `python period_regulator.py` with python-flint and assertions enabled. The [implementation](period_regulator.py) builds the divided polynomials modulo $p^2$, checks divisibility at every coefficient, and checks consistency and uniqueness of the solutions. It also compares the entire resulting arithmetic row including the cancellation against the original series and global symbol calculations in [the lifted system](lifted.py), using the earlier [auxiliary corrections](auxiliary.md) when needed.

All [393 comparisons](period_regulator.txt) agree. These include all 380 nonexceptional indices from $n=8$ at primes 11 through 89, with every system checked through $q=7$, and 13 further indices $n=(p+1)/2$ up to $p=907$. For the latter the output gives $p,n$ followed by the nullities after $1,2,3,5,7,11,13$ in order, stopping when zero is reached. The auxiliary norm witnesses printed by the reference calculation are retained. At $p=883$ and $907$ the last null direction persists until $q=13$.

[Lean](PeriodRegulator.lean) checks the determinant, complementary factorization, duplication step, endpoint and cancellation identities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/PeriodRegulator.lean` from `notes/uniform-fermat/lean`. The analytic comparisons, the modular forms input and the numerical computations are outside these lemmas.
