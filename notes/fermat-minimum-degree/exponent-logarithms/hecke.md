# Hecke operators in the weighted exterior calculation

**Research draft.** This gives a uniform rank theorem for an enlargement of the **auxiliary** linear system (102) in [the weighted calculation](weighted.md). It also constructs the exterior rows using a single rational variable after specialization. This is distinct from the outstanding rank problem (104) for the actual orbits of the finite logarithm. The arguments need independent review.

Let $p\ge11$ be prime, $P=p-1=2g$, $8\le n\le p-3$ even, $d=n-2$ and $m=P-d$. Consider the exterior coordinates
$$
             e_{P-i}\wedge e_{P-j},\qquad i+j=d,\quad 2\le i<j,\quad i,j\text{ even}.
$$
Use the global unit hypotheses of [the lifted comparison](lifted.md) for interpreting these coordinates as a basis. The matrix assertion below is independent of those hypotheses.

**Theorem.** Use the first family of (102) and the rows below for all auxiliary primes
$$
                        q\le \lfloor (n+p+1)/12\rfloor .
$$
These rows have full column rank over $\mathbb F_p$ if and only if $p$ does not divide the numerator of $B_n$. Each row is the exterior boundary modulo $p$ of a combination of global Steinberg symbols. In the unit basis the rows have zero coefficients on every other pair of character $m$, including the valuation pair. Consequently, when $p\nmid B_n$, the indicated exterior vectors can be isolated without any guess about the rank of the two initial families. At irregular indices this theorem concerns a matrix kernel and does not assert nonvanishing of the cup product.

The connection between cyclotomic symbols and Eisenstein eigensystems has a substantial history. See [Busuioc on level-one modular symbols](https://repository.royalholloway.ac.uk/file/2e677d71-8104-1a6a-134b-e33c50ce5710/9/busuioc1.pdf), [Sharifi on cup products and periods](https://www.math.ucla.edu/~sharifi/publ/conjecture.pdf), and [Sharifi–Venkatesh on torus symbols and Hecke equivariance](https://www.math.ucla.edu/~sharifi/publ/eisensymbol.pdf). We give the concrete calculation for our exterior system, including the precise binomial weights and the passage to the reduced period space.

## The rational function identity

For a prime $q\ne p$ set
$$
 \mathcal M_q=\{(a,b,c,e)\in\mathbb Z_{\ge0}^4:
                      ae-bc=q,\ a>b,\ e>c\}.
$$
Both $a,e$ are at most $q$. Write $D(u)=2-u-u^{-1}$, $D_{a,c}=D(U^a V^c)$. Use exterior products in the multiplicative group with coefficients in $\mathbb Z_{(p)}$ and define
$$
 \mathcal W_q(U,V)=
  \sum_{\mathcal M_q}D_{a,c}\wedge D_{b,e}
  -D_{q,0}\wedge D_{0,q}-q D_{1,0}\wedge D_{0,1}.                           \tag{119}
$$
Modulo Steinberg relations this is a multiple of $U\wedge V$ in $\mathbb Q(U,V)$.

To prove this, take tame symbols as a function of $V$ over $\mathbb Q(U)$. Every interior column $v=(a,c)$ with $ac\ne0$ is primitive, since its common divisor divides $q$ and $0<c<q$. It occurs once as a first column and once as a second. Indeed, if the other column on the right is $w=(b,e)$, the preceding column is $u=r v-w$ with $r=\lceil e/c\rceil$. Then $u_1>a$ and $0\le u_2<c$, and $\det(u,v)=q$. Uniqueness follows from primitivity and the half-open interval for $b$ or $u_2$. The reverse construction follows by reflecting the matrices about their antidiagonals. On $U^aV^c=1$ the monomials for $u,w$ are inverse, so their $D$ values agree. Thus all interior tames cancel. Different rays have no common zero here since $U$ is transcendental.

For the vertical axis the positive terms with $b=0$ are
$$
   D_{q,0}\wedge D_{0,1}
       +\sum_{c=0}^{q-1} D_{1,c}\wedge D_{0,q}.
$$
At a primitive $q$th root $V$ the product of the $D(UV^c)$ is $D(U^q)$, by the product of cyclotomic linear factors. At $V=1$ it is $D(U)^q$. All zeros of the second entries have order two, so (119) cancels those tames too.

At $V=0$ every factor with $c>0$ has leading term $-U^{-a} V^{-c}$. Those terms give only powers of $U$ up to signs. The horizontal-axis terms with $c=0$ contribute $D(U^q)^{-q}D(U)^{-q}$ in the convention $f^{v(g)}/g^{v(f)}$, canceled by the two subtractions. Thus subtracting an integral multiple of $U\wedge V$ kills the remaining finite tame symbol. By [Milnor's sequence for a rational function field](https://faculty.as.virginia.edu/sites/uva-as-faculty/files/Algebraic_KTheory_and_quadratic_forms.pdf#page=8), what remains comes from the coefficient field. Specialization by leading coefficients at zero gives zero there. Indeed only the terms $D(U^a)\wedge U^b$ can matter, with $a=1$ or $q$, and $D(U^a)=-(1-U^a)^2/U^a$ makes these zero by Steinberg since $a$ is invertible. Signs are immaterial throughout. Leading-coefficient specialization preserves the relations, as follows by considering the sign of the valuation of the symbol argument. This proves the claim.

## Specialization and weights

For each $1\le h\le p-1$ specialize to $U=\zeta^h,V=\zeta$ with $\zeta$ a primitive $p$th root. Drop each term with either factor zero. The resulting exterior vector $W_q(h)$ is a Steinberg boundary. For example first specialize $U$ to $V^h$, then $V$ to $\zeta$, using leading coefficients at both steps. A zero factor at the second step occurs at an interior ray and its two other factors agree there. They are nonzero since $p\nmid q$. The two terms cancel, accounting for the dropping convention. The multiple of $U\wedge V$ contributes zero. A symbol which degenerates in a specialization has boundary zero or a Steinberg boundary by the leading-coefficient rule.

For $2\le z<d/2$ even, take the character-$m$ part of
$$
                      -\sum_{h=1}^{p-1}h^z W_q(h).                          \tag{120}
$$
On $D(\zeta^l)$ the coordinate at $e_i$ is $l^i$ for even $i>0$, by the definition of $e_i=2C_i$ in [the global calculation](lifted.md). Its coordinate at $e_0=D(\zeta)$ projected to the invariant line is one. With positive powers the dropped terms can simply be included using zero powers of the **base** $l=0$, i.e. $0^i=0$ for $i>0$. At a valuation pair use the constant one for index zero even at such a base. This gives the same sum by the same cancellation at interior rays. Thus pairs of indices summing to $m$ vanish by the power sums since $0<z$ and $m+z<P$. The only remaining sum of indices in the character is $m+P$, exactly the pairs in the statement.

For $i+j=d$ the contribution before antisymmetrizing from one matrix is
$$
 -\sum_h h^z(ah+c)^{P-i}(bh+e)^{P-j}
             =q^{-d}[R^i](eR-c)^z(a-bR)^{d-z}.                             \tag{121}
$$
Indeed extend to the projective line assigning zero to $0,\infty$ and the two zeros of the linear forms. Substitute $R=(ah+c)/(bh+e)$, so $h=(eR-c)/(a-bR)$ and $bh+e=q/(a-bR)$. The value at an omitted nonzero finite $R$ is zero since $0<z<d$. Apply the power sums on $R\ne0$, using $d<P$. The two subtractions in (119) yield $-q^{-d}(1+q^{d+1})\mathbf1_{i=z}$ before reversing the wedge.

## The kernel as period polynomials

Extend a column of unknowns $c_i$ by $c_{d-i}=-c_i$, setting a middle value to zero. Form
$$
        F(X,Y)=\sum_{0<i<d,\ i\ {\rm even}}\binom di c_i X^iY^{d-i}.
$$
It is even in each variable and alternating, and vanishes on the axes. The binomial diagonal is invertible over $\mathbb F_p$. The first family of (102), after multiplying each row by $\binom dz$, now reads
$$
           [X^zY^{d-z}]\big(F(X+Y,Y)+F(X,X+Y)-F(X,Y)\big)=0 .
$$
This follows by the factorial formula for the binomial coefficients. By alternation these equations hold at all even $z$, including the endpoints where the two values on the diagonal vanish. Put
$$
  D_F(x,y)=F(x,y)-F(x+y,y)-F(x,x+y)=F(x,y)+F(y,-x-y)+F(-x-y,x).
$$
The last expression is cyclic on the triple and alternating. Vanishing of the even part in $y$ gives
$D_F(x,y)=D_F(y,-x-y)=-D_F(y,x+y)=D_F(x+y,y)$.
Since $d<p$, a comparison at the next-to-highest power of $x$ shows that $D_F$ must be independent of $x$. Thus $D_F=0$.

For the extra rows let
$$
     \mathcal T_q F=\sum_{(a,b,c,e)\in\mathcal M_q} F(eX+bY,cX+aY).
$$
The matrices $\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)
=\left(\begin{smallmatrix}e&b\\ c&a\end{smallmatrix}\right)$ are exactly those of determinant $q$ with $A>C\ge0$, $D>B\ge0$. By (121), the row of (120) multiplied by $q^d\binom dz$ gives the coefficient at $X^zY^{d-z}$ of
$$
              \mathcal T_q F-(1+q^{d+1})F .                                \tag{122}
$$
Indeed
$$
 \binom dz [R^i](eR-c)^z(a-bR)^{d-z}
       =\binom di [X^zY^{d-z}](eX-bY)^i(aY-cX)^{d-i}
$$
by matching the terms with the same power of $e$. The signs on the right cancel for even $i,z$.

### Reduction of the period space

Write $V$ for binary forms of degree $d$ and $W$ for the simultaneous kernel of $1+S$ and $1+U+U^2$ under substitution, where
$$
             S=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
             U=\begin{pmatrix}1&-1\\1&0\end{pmatrix}.
$$
The involution $\epsilon=\operatorname{diag}(-1,1)$ preserves $W$, since it conjugates $S$ to $S$ and $U$ to $SU^{-1}S^{-1}$ projectively. The even space $W^+$ consists precisely of alternating even forms satisfying $D_F=0$, as seen by replacing $y$ with $-y$. Removing the axis coefficients amounts to choosing a representative modulo $E=X^d-Y^d$ in $W^+$.

Over $R=\mathbb Z_{(p)}$, $W$ reduces onto the same kernel over $\mathbb F_p$. In fact the two averaging projectors for $S,U$ map $V$ onto the direct sum of their images when used together. To see surjectivity modulo $p$, a relation between the two components would produce a nonzero functional on $V$ invariant by both $S,U$, hence by the upper and lower unit translations. Invariance under $X\mapsto X+Y$ kills the values on $X^iY^{d-i}$ for $0\le i<d$ successively, by taking differences with exponent $i+1$. The opposite translation also kills the last value. The image spaces of the projectors are direct summands. Nakayama's lemma and a splitting therefore give the assertion over $R$ and base change for the kernel. Projection to the even part and removal of the two axis terms commute with reduction.

### The Hecke convention

Over $\mathbb C$ we use the classical even period isomorphism from level-one cusp forms of weight $n$ onto $W^+/\langle E\rangle$. See [the period polynomial description, `2.1](https://web.math.utk.edu/~mjameso2/research/07.pdf#page=4) and [Zagier on Hecke operators and periods](https://people.mpim-bonn.mpg.de/zagier/files/scanned/HeckeOperatorsAndPeriodsModForms/fulltext.pdf#page=3). Here are details of equivariance for our matrix convention. Write
$$
 R_f(X,Y)=\int_0^{i\infty} f(t)(X-tY)^d\,dt .
$$
Using $T_q f(t)=q^{n-1} f(qt)+q^{-1}\sum_{r=0}^{q-1}f((t+r)/q)$ gives
$$
 R_{T_q f}=R_f(qX,Y)+
 \sum_{r=0}^{q-1}\int_{r/q}^{i\infty} f(t)(X+rY-qtY)^d\,dt .
$$
Apart from $\operatorname{diag}(q,1)$ each matrix of $\mathcal T_q$ has a unique label $r\bmod q$ with $Ar\equiv B,\ Cr\equiv D$. Indeed its first column is nonzero modulo $q$ by the bounds and the exception. On the path with endpoints
$$
           r/q-B/(qA),\qquad r/q-D/(qC)
$$
(use the cusp at infinity for $C=0$), substitute
$$
           t=\frac{((D-Cr)/q)z+(Ar-B)/q}{-Cz+A}.
$$
This matrix has determinant one and gives precisely $R_f(AX+BY,CX+DY)$ in the integral. The paths concatenate. For $C>0$ the next matrix has rows $(C,D)$ and $l(C,D)-(A,B)$ where $l=\lceil A/C\rceil$. This is the same neighbor rule as for (119), with coordinates exchanged, and preserves the label. The inverse is unique and $A$ decreases along the path. There is one start $B=0$ per label, $\operatorname{diag}(1,q)$ for $r=0$ and $(A,C,D)=(q,r^{-1}\bmod q,1)$ otherwise. The integrals add by holomorphicity and cuspidality. This proves $\mathcal T_qR_f=R_{T_q f}$. It also holds on even parts, by applying the same identity to $\overline{f(-\bar t)}$ whose periods are the negative conjugate of the reflected periods, and using the real Hecke coefficients. The same telescoping of rows gives $\mathcal T_q E=(1+q^{d+1})E$.

Consequently $\mathcal T_q$ preserves $W^+$ and the line of $E$ over $\mathbb C$, hence over $R$ and by the base change above over $\mathbb F_p$. For a period polynomial (122) is already even and alternating. Thus the vanishing tested at the indicated $z$ is exactly the eigenvalue condition in the quotient.


### Exact criterion

Use only the primes up to $L=\lfloor(n+p+1)/12\rfloor<p$. We explain why the simultaneous eigenvalue system $1+q^{n-1}$ occurs modulo $p$ on the reduced period quotient precisely when it occurs on cusp forms. In dimension zero neither space has such an eigenvector. Otherwise use the two $R$-lattices, the quotient above and cusp forms integral in the Fourier parameter $t$. The latter has a triangular basis with first coefficients one at orders $i$ given by $\Delta^i E_4^a E_6^b$ for $i\ge1$, $4a+6b=n-12i$. Here one takes one choice per allowable $i$. Together with the term for $i=0$ this gives the usual level-one basis for all forms, and in particular the vanishing test through $\lfloor n/12\rfloor$, also after reduction. The Fourier coefficient formula gives Hecke stability.

The $R$-algebra of the indicated commuting operators is finite and acts faithfully on both lattices by the complex comparison. If the indicated system occurs on one reduction, evaluation at its eigenvalues defines a maximal ideal of this algebra containing $p$. Localizing the other lattice there is nonzero by faithfulness and finite generation, and stays nonzero modulo $p$ by Nakayama. The reduced local algebra is Artinian. A last nonzero power of its maximal ideal acting on this module supplies a common eigenvector, in the corresponding summand of the reduction. This argument needs no semisimplicity after reduction.

Use the Eisenstein series
$$
                G_n=-B_n/(2n)+\sum_{r\ge1}\sigma_{n-1}(r)t^r .
$$
It is integral at $p$ since $n<p-1$ (also immediate from the Bernoulli recurrence). If $p\mid B_n$, its reduction is cuspidal and nonzero, with the required eigenvalues. For example subtract its constant term times $E_4^a E_6^b$ of weight $n$ before reduction. Conversely, let $f$ be a nonzero reduced cusp eigenform for the indicated operators. The relation
$$
 a_{qr}(f)=(1+q^{n-1})a_r(f)-q^{n-1}a_{r/q}(f)
$$
with nonintegral subscripts giving zero, implies $a_r(f)=a_1(f)\sigma_{n-1}(r)$ for $1\le r\le L$. Thus $a_1(f)\ne0$ by the vanishing test. Normalize it to one.

Now $\theta(f-G_n)$ for $\theta=t\,d/dt$ is a reduced form of weight $n+p+1$ vanishing through $L$, hence zero. The theta operator is injective here. Any nonzero form of weight $0<n<p-1$ has filtration $n$, which is prime to $p$, so its theta image has filtration $n+p+1$ by [the filtration formula in Citro–Ghitza, `2.4, Proposition 1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4FB8F222FFAE0C11564ED6F9DA412105/S1461157013000132a.pdf/computing-level-one-hecke-eigensystems-mod-dollarpdollar.pdf#page=3). Comparing constants gives $p\mid B_n$. This proves the theorem.

## Short specializations for computing the regulator

Choose $H,K\ne0$ with $H\equiv hK\bmod p$ and $|H|,|K|\le M=\lfloor\sqrt p\rfloor$. In fact among the circular gaps between the $M+1$ distinct multiples $0,h,\ldots,Mh$ modulo $p$ there is one of length at most $p/(M+1)<M+1$. Substitute $U=u^H,V=u^K$ in (119), initially in $\mathbb Q(u)$. This can be done by leading coefficients, first taking $U=u^H$ with $V$ independent. Drop zero terms as before. The ray cancellation now applies to identically zero factors. The resulting expression in $D_i=2-u^i-u^{-i}$ has zero Milnor class away from $2$ and $q$ since $U\wedge V$ specializes to zero.

For example suppose $2qM<g$. All nonzero indices have absolute value at most $2qM$. The wedges descend to $\mathbb Q(u+u^{-1})$ and their finite tame symbols are trivial away from $2,q$ there. Indeed each upstairs tame is the image of the downstairs tame raised to the ramification index, one or two. All monic irreducible factors downstairs have degrees at most $qM$, since those degrees are at most $\max(1,\varphi(|i|)/2)$ for $D_i$. The [bounded-degree descent and annulus calculation](auxiliary.md#keeping-the-degrees-under-control) therefore apply to this sum, with the possible constant wedge contributing zero in nonzero character. At $u=\zeta$, apply $\sigma_{K^{-1}}$ to recover the slope $h$, multiplying the character-$m$ answer by $K^{-m}$. The smallness condition is for this computational method only. It played no role in the rank assertion. The [divided polynomial method](period-regulator.md) computes the regulator without that restriction.

## Checks

Run `python hecke.py` with python-flint and assertions enabled. The [program](hecke.py) checks the weighted exterior calculation, including the low and valuation pairs, by direct summation at all primes 11 through 43 and $q=2,3,5,7$, giving 10,244 comparisons. It also works over the integers in the unscaled monomial basis at all 79 even weights 8 through 164. At each stage it takes the index of the row lattice by Hermite reduction and removes all prime factors at most $d+4$, outside the range $p\ge d+5$. It compares this to the numerator of $B_n$ with the same factors removed.

The [output](hecke.txt) gives weight, rational nullity before Hecke operators, number of decimal digits in the index ratio after $2$, index ratio after $2,3$, and last auxiliary prime used. After $2,3$ the two stripped integers agree except at
$$
                (n,p)=(70,139),(106,211),(142,283),(154,307)
$$
where the ratio is the displayed $p$. Adding $5$ removes the first two extra factors, and adding $7$ after $5$ removes the last two.

[Lean](HeckeRows.lean) checks the neighbor inequalities, determinant and range bounds, the fractional substitution identities, the translation of the three-term deficit and the residue label at a shared ray. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/HeckeRows.lean` from `notes/uniform-fermat/lean`. The symbol identities, period and modular form arguments and rank computations are outside this formalization.
