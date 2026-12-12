# Logarithm digits along the entire reduction line

**Research draft.** Work with rational logarithm digits as in [the plane descent](plane.md). Let $D=p-3$, $c=p-a-b$, and view a digit as the linear functional
$$
 \lambda_z(U^{a-1} V^{b-1} W^{c-1})=(-1)^c z_{ab}
$$
on ternary forms of degree $D$ over $\mathbb F_p$. Write $L=U+V+W$. Call the digit of order at most $s$ along the line if it kills $L^{s+1}$ times all forms of degree $D-s-1$. This includes arbitrary sums of evaluations and partial derivatives through order $s$ at arbitrary geometric points of $L=0$. Indeed after a linear change taking $L$ as one coordinate, the normal derivatives through order $s$ on that line span the dual of this quotient over the algebraic closure.

**Claim.** At every regular prime $p\ge17$, a rational logarithm digit of order at most **four** along the line is zero. This excludes a space of dimension
$$
                  \binom{D+2}2-\binom{D-3}2=5p-20
$$
except for zero. For order at most **three**, the four equations $W_1=W_0=W_{-1}=W_{-3}=0$ alone suffice, starting at $p=11$. The argument imposes no bound on the number of centers. The [one-cusp result](cusp-jets.md) reaches higher orders when only one cusp is used. These arguments depend on the arithmetic inputs cited below and need independent review.

## The change of variables

Define the ternary form and the associated inhomogeneous binary polynomial
$$
 \begin{aligned}
 F(A,B,C)&=\lambda_z((AU+BV+CW)^D),\\
 T(X,Y)&=e^{X+Y}F(e^X,e^Y,1)\pmod{(X,Y)^{D+2}},
       \qquad T=\sum_{t=0}^{D+1}T_t .                                      \tag{146}
 \end{aligned}
$$
Here $T_t$ is homogeneous of degree $t$. All series stop below degree $p$. The condition of order at most $s$ is equivalent to $T_t=0$ for $t<D-s$. In fact the Taylor expansion at $A=B=C=1$ reads off $\lambda_z(L^{D-t}U^iV^{t-i})$ in degree $t$ on $C=1$, with unit multinomial factors. The variables $U,V,L$ are independent. The exponential change of chart has invertible linear term and unit prefactor.

All digits are recovered from $T_{\le D}$ because
$$
 F(1+x,1+y,1)=\frac{T(\log(1+x),\log(1+y))}{(1+x)(1+y)}
                     \pmod{(x,y)^{D+2}}
$$
and the left side has degree at most $D$. In particular if $T_{D+1}=0$, we have a further identity
$$
 0=\sum_{t=0}^D [D+1]\frac{T_t(\log(1+x),\log(1+y))}{(1+x)(1+y)},             \tag{147}
$$
where the brackets extract the indicated homogeneous part.

Write $q=a+b$, $u=a/q$, and $W_{-j}(u)=\sum_{a/q=u}\binom qa q^{-j}z_{ab}$. The coefficient of $A^{a-1}B^{b-1}C^{c-1}$ in $F$ equals $D!ab\binom qa z_{ab}$ by Wilson's identity. In $T$ this multiplies $\exp(aX+bY)$. Thus for $-1\le j\le D$,
$$
 T_{D-j}=\frac{D!}{(D-j)!}\sum_{u\ne0,1} u(1-u)W_{-j}(u)
                     (uX+(1-u)Y)^{D-j} .                                   \tag{148}
$$
Here we used $q^{D-j+2}=q^{-j}$. A homogeneous polynomial in $\partial_X,\partial_Y$ of degree $h$ increases $j$ to $j+h$ on the right, retaining $W_{-j}$ multiplied by the same polynomial in $(u,1-u)$. This applies whenever $j+h\le D$. In particular the [common equations (81)](homogeneous.md) turn into constant-coefficient differential equations on the homogeneous pieces.

## One surviving layer

By the [four zero moments](homogeneous.md) we have
$$
                 T_{D+1}=T_D=T_{D-1}=T_{D-3}=0 .
$$
For $p=11,13$ the range of $j$ for $W_{-3}$ follows by the [same interpolation](cusp-jets.md#longer-homogeneous-relations) since the number of distinct noncuspidal roots is eight in both cases. The noncuspidal prime-field roots are respectively the empty set and $\{4,10\}$ by substitution.

At order at most three only $T_{D-2}$ remains. Order its monomials $X^aY^{D-2-a}$ by increasing $a$. In (147) read the coefficients of $x^{a+3}y^{D-2-a}$ in **decreasing** $a$. Only indices at least $a$ can contribute since the second power cannot decrease. The diagonal coefficient is
$$
  [v^3]\frac1{1+v}\left(\frac{\log(1+v)}v\right)^a
                     =-\frac{(a+3)(a+4)^2}{48}.                             \tag{149}
$$
This follows by the binomial expansion. It is a unit for every $0\le a\le p-5$. Equivalently one can read the same system with the two variables exchanged. This proves the first exclusion.

## Two annihilators

Write $J(x,y)=xy(x+y)$ and $S(x,y)=x^2+xy+y^2$. Put $\partial=(\partial_X,\partial_Y)$. At order at most four only $A=T_{D-2}$ and $B=T_{D-4}$ remain. For $p\ge17$,
$$
                          J(\partial)A=0.                                   \tag{150}
$$
Indeed use [equation (26)](bernoulli.md) in (148), with $T_{D-5}=0$ and $B_{p-3}\ne0$ by regularity.

For clarity, (26) is stated there from $p=23$. For $17,19$ use the [enlarged plane argument](cauchy.md#a-second-argument-for-index-eight) just through $j=5$. The interpolation range is sufficient since $g=(p-1)/2\ge8$. There exists a wild block as at most $(p-3)/2$ arguments are double roots of $\ell$. Include its local direction $D_{\rm loc}$ from [(29)](bernoulli.md#the-local-direction) and all its permutations. The required remaining depth after the two divisions is $g-2-j\ge1$, and all indices $n=j+1$ used in [(33)–(34)](primitive.md#removal-of-the-poles) are below $g$. The common coefficient on $W_{-2}$ at $j=5$ is a scalar times $J(u,1-u)$. On this direction the ratio is $d_6/d_3=b_3/2=-B_{p-3}J(u,1-u)/6$, with $W_{-2}\ne0$, giving the same (26).

For $p\ge41$ we claim in addition
$$
                         (JS)(\partial)B=0 .                                \tag{151}
$$
Here it is enough to isolate the diagonal term in the Jacobi action. Use the [cochains (39)–(42)](derivative.md#two-input-series-and-the-grading) on all arguments with input $k=2$ as in [the shifted calculation](shifted.md#the-input-for-the-cochains), through $N=10\le g-3$. These comparisons are per quotient. We will use no global symbol combinations. Write $Z_n=W_{1-n}$. On the section $(u,1-u)$ we have
$$
                   b_3=\beta_3 J,\quad b_5=\beta_5 JS,\quad
                   b_7=\beta_7 JS^2,\qquad \beta_i=-B_{p-i}/i .
$$
In (41) the scalar series $h_u$ equals $1$ through degree five. Indeed the torsion input has $Z_n=d_n$ with generating series $\exp(\sum b_i T^i)-1$. Through degree eight the latter has only the single and double products. The left side for torsion is $b_n$. Taking $h_u=1$ gives exactly these values because $e_{i,j}+e_{j,i}=-1$ cancels the double products. The coefficients of $h_u$ through degree five are unique since $d_3\ne0$. Therefore, using $Z_4=0$,
$$
 f_{10}(\tau_{10};u)=Z_{10}+e_{3,7} b_3 Z_7+e_{5,5} b_5 Z_5+
                 (e_{7,3} b_7+[T^7]h_u) Z_3 .                              \tag{152}
$$
We need care with $[T^7]h_u$. To see it vanishes, apply the same torsion comparison in degree ten. The degree-nine comparison may give $[T^6]h_u\ne0$, but this multiplies $d_4=0$ in degree ten. Products of three odd factors have odd degree and products of four start at degree twelve. The remaining double products cancel by (42) again, forcing $[T^7]h_u=0$.

In (39), $f_4=0$ and $f_i=Z_i\chi_{i-1}$ for $i=3,5,7$. These cochains are additive by the lower bounds on the weights, using $f_4=0$ for $i=7$. Use the [unit character argument](derivative.md#interpolation-of-the-actual-global-cochains) and (41) at their own functionals to obtain the asserted values, beginning at $i=3$. For $f_{10}$ the additivity error is
$$
       - b_3 Z_7\,\chi_2\otimes\chi_6
       - b_5 Z_5\,\chi_4\otimes\chi_4
       - b_7 Z_3\,\chi_6\otimes\chi_2 .
$$
The possible double action on $f_4$ vanishes.

Take any coefficient of the operator
$$
  \mathcal P(H)=\sum_{u\ne0,1}u(1-u)H(u)(uX+(1-u)Y)^{D-9}
$$
as a functional $\Lambda$ of functions of $u$. By (148) it kills $Z_{10}$ and $b_3 Z_7$ since $T_{D-9}=T_{D-6}=0$. It kills $b_7 Z_3$ by (150). Thus the cochain
$$
             \Lambda(f_{10})+\tfrac12\Lambda(b_5 Z_5)\chi_4^2
$$
is an additive character, where the square is pointwise. Its power-class character is $1-10$ and it is unramified outside $p$, so it vanishes by regularity. Evaluate at $\tau_{10}$, which kills $\chi_4$. By (152) and $2e_{5,5}=-1$ this gives $\Lambda(b_5 Z_5)=0$. Use (148) again and $\beta_5\ne0$ to obtain (151).

## Separating the five directions

We give the binary form argument over the algebraic closure. For a homogeneous operator $Q(\partial)$ of degree $r$ on forms of degree $t$, with $r\le t<p$, the kernel has dimension $r$. Indeed its transpose for the differential pairing is multiplication by $Q$, which is injective. For a direction $(a:b)$ set $M=aX+bY$. If $Q(a,b)=0$ with multiplicity $h$, all forms
$$
                       M^{t+1-h}\operatorname{Sym}^{h-1}
$$
belong to the kernel. Here and below $\operatorname{Sym}^m$ means all binary forms of degree $m$. The factor $(b\partial_X-a\partial_Y)^h$ already kills the indicated subspace. Such subspaces in distinct directions are independent whenever their dimensions sum to at most $t+1$. Indeed the annihilator of one in the dual forms of degree $t$ consists precisely of the multiples of $(bx-ay)^h$, by inclusion and dimension. For the intersection use the product of the coprime powers. This proves the independence and gives the full kernel for any $Q$.

Apply this to (150) and (151). $A$ is a sum of pure powers in the three directions $x,y,x-y$ in the output variables of (147), and $B$ is a sum of pure powers there and at the two roots of $S(a,b)=0$. All roots are simple. Put $n=D+1$ and consider one input $(aX+bY)^t$, $t=n-k$, where $k=3$ or $5$.

* For a cusp direction the logarithmic substitution preserves the factor $M=ax+by$. The output in (147) is divisible by $M^t$ with no further copy. For $M=x$ or $y$ use the coefficient $(-1)^k$ of the other variable to power $k$ after division and restriction to $M=0$. For $M=x-y$ the quotient of the logarithm difference by $x-y$ restricts to $1/(1+y)$. The coefficient is then $[y^k](1+y)^{-t-2}=(-1)^k\binom{n+1}k\ne0$.
* At either root of $S$ we have $k=5$. The output is divisible by $M^{t-k}$. Modulo one further power of $M$ it is
$$
             \binom tk M^{t-k}\left(-\frac{ax^2+by^2}{2}\right)^k .
$$
Indeed to replace $k$ linear factors one must choose exactly $k$ quadratic terms and no denominator terms of positive degree. The quadratic evaluates at $(b,-a)$ to $-ab(a+b)/2\ne0$. Also $k\le t<p$.

The needed dimensions in degree $n$ are therefore at most six per cusp and eleven per other direction. Their sum $40$ is at most $n+1=p-1$ when $p\ge41$. Thus (147) holds separately in each direction. The highest loss of powers of $M$ first kills the corresponding coefficient in $B$ and then the one in $A$. This proves the claim in the large range.

## Small primes and replay

For $17\le p<41$ regular, the following direct calculation suffices. Form a matrix on the original $z_{ab}$ coordinates. For each $u$ use the four zero moments and $W_{-5}+(B_{p-3}/6)u(1-u)W_{-2}$. Add the rows
$$
              \left(ab\binom{a+b}a a^i b^{t-i}\right)_{a,b}
                         \qquad(0\le i\le t<D-4)
$$
from the low coefficients of (146). The [rank calculation](line_jets.py) gives the following full ranks.

| $p$ | 17 | 19 | 23 | 29 | 31 |
|---|---:|---:|---:|---:|---:|
| Rank | 120 | 153 | 231 | 378 | 435 |

The prime 37 is irregular ($37\mid\operatorname{num} B_{32}$). Even imposing all five displayed moment conditions there leaves a one-dimensional kernel in this test. This is an algebra check only.

Run `python line_jets.py` with python-flint and assertions enabled. The program also checks the two charts and (148) with deterministic test vectors on 58,971 coordinates at the primes from 11 through 113. It tests independence of the eight outputs from the allowed powers at each prime in that interval from 41.

[LineJets.lean](LineJets.lean) checks the cubic coefficient calculation after clearing denominators, the triangular elimination over $\mathbb F_p$, two Jacobi polynomials, the scalar cancellation for (151), the transverse quadratic and the range bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/LineJets.lean` from `notes/uniform-fermat/lean`. The charts, binary form argument and cochain comparisons are manuscript proofs.
