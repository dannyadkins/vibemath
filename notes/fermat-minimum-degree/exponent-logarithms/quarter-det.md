# A growing interval past half the exponent

**Research draft.** Put $g=(p-1)/2$. Here are two ways to choose an integer $C\ge16$ for the results below at regular prime exponents.

1. They hold at **every regular prime** satisfying
$$
                         p>(300C)^{5000C^2}.                                \tag{233}
$$
   Thus $C$ can grow on the order of $\sqrt{\log p/\log\log p}$.
2. For fixed $C$ they hold for regular $p>300C$ outside an explicit set of at most $50000C^3$ primes. Thus one can take $C=\lfloor p^\alpha\rfloor$ for any fixed $0<\alpha<1/3$ after excluding a set of primes of density zero among **all primes**. This makes no density assumption on regular primes.

The old [fixed interval calculation](half-window.md) remains much better numerically for modest $p$. Here the advance is the unbounded interval. The arithmetic and analytic arguments and their combination with the new determinant proof need review.

### Consequences on $X^p+Y^p+Z^p=0$

Throughout, reductions count geometric conjugates with multiplicity at the exponent prime. The standard points are the three rational cusps and the pair $(w,1-w,-1)$ with $w^2-w+1=0$.

* Through degree $g+C$, a rational effective divisor with only standard reductions is supported on the standard points. In particular there are no nonstandard points over any number field in this range with a single place above $p$, by the [one-place argument](edge-gcd.md#deducing-the-field-statement).
* More generally consider a rational effective divisor of degree $d\le g+C$. Suppose that, away from the standard points and the three equal-coordinate nodes in reduction, each occupied node has multiplicity at most three outside $\mathbb F_p$ and at most six in $\mathbb F_p$. The divisor is uniquely determined among rational effective divisors by its reduction. If it is the Galois orbit of a noncuspidal closed point, every coordinate permutation of the point is a conjugate. Outside the standard pair the degree is then a multiple of six and the field of the point has an $S_3$ subgroup of automorphisms.
* A failure of either uniqueness or permutation symmetry in this degree range requires a free six-point permutation orbit of reductions whose invariant has degree $f$ over $\mathbb F_p$ with
$$
                              42 f < 2C+4.                                  \tag{234}
$$
  In particular if $f_0$ is the least factor degree of [the invariant polynomial $T_p$](moments.md#one-variable-for-each-geometric-orbit), we have
$$
                              D(p)\ge\min(g+C+1,6f_0).
$$
  This last statement follows since every free orbit and its Frobenius images use at least $6f_0$ places in the multiset. In their absence the second assertion applies. After excluding standard-only reductions the equal-coordinate triple is the only possibility, giving $f_0=1$ and the multiple-of-six conclusion.

The proof uses an exact determinant valuation over the rationals. It does not establish elimination of all nonstandard reductions or the general minimum.

## The determinant

Let $3G''=1-(G')^3$, with $G(0)=G'(0)=0$, and $H(V^3)=6G(V)/V^2$. For any **odd** integer $B$, positive or negative, take $b=B/4$. Recalling [(166)](half-window.md#the-common-series-at-the-pair), define for $j\ge0$
$$
 V_j(t)=t^{2j}\sum_{i\ge0} v_{j,i} t^i,\qquad
 v_{j,i}=6^{3i}\frac{(b-3j)_{\underline{3i}}}{(2b-6j)_{\underline{3i}}}
                     [X^i]H(X)^{b-3j-3i}.
$$
Write $(x)_{\underline k}=\prod_{r=0}^{k-1}(x-r)$. For $a\ge0$, $n=2a+1$, and **any** polynomial $D_0(t)$ with coefficients in $\mathbb Z_{(2)}$ and constant term one, put
$$
                    M_{k,j}=[t^{n-k}]D_0(t)V_j(t),\qquad 0\le k,j\le a.
$$
Here $\mathbb Z_{(2)}$ consists of rationals with odd denominator. We prove
$$
                          v_2(\det M)=-3(a+1)(a+2)/2 .                       \tag{235}
$$
In particular the consecutive square minor never vanishes over the rationals. The difficulty in reducing modulo two is that the interpolation nodes of the proof are all odd.

### Coefficients after scaling

Put $P(X)=H(8X)$ and $\lambda_l=[X^l]XP'/P$. We have
$$
         P\in1+4X\mathbb Z_{(2)}[[X]],\qquad
         \lambda_1/4\equiv1\bmod2,\qquad 8\mid\lambda_l\quad(l\ge2).          \tag{236}
$$
Indeed take $E(x)=G(3x)/3$, $z=E'$, so $z'=1-z^3$, and let $\mathcal D=(1-u^3)d/du$. For $r=3i+2$ we have
$$
    [X^i]P=8^i\frac{2E^{(r)}(0)}{3^{3i}r!},\qquad
                        E^{(r)}(0)=(\mathcal D^{r-1}u)(0).
$$
The ideal $(4,2u^2,u^4)$ in $\mathbb Z[u]$ is stable under $\mathcal D$. Modulo it $\mathcal D^4u\equiv2$, as follows from $-6+90u^3-189u^6+105u^9$. Therefore $4\mid E^{(r)}(0)$ for $r\ge6$. Use $v_2(r!)\le r-1$ and, for odd $r>1$, $v_2(r!)\le r-2$. This gives divisibility by four for $i\ge2$ and by eight for odd $i\ge3$. The coefficient at one is $-8/270$. Now $XP'$ has the required divisibilities and multiplying by $1/P$ preserves them.

### Interpolating ratios

Let $\mathcal A$ be the ring of fractions of polynomials in $Y$ over $\mathbb Z_{(2)}$ with denominators reducing to the **constant polynomial one** modulo two. It admits reduction to $\mathbb F_2[Y]$, and every element reducing to one is invertible. Define
$$
       \alpha(Y)=b-3(n+Y)/2,\qquad
       U_i(\alpha)=i!\,[X^i]P(X)^\alpha .
$$
The notation $U_i(\alpha)$ allows any exponent, including a polynomial in $Y$. For the indicated exponent, differentiation gives
$$
       U_i=\sum_{l=1}^i \alpha\lambda_l (i-1)_{\underline{l-1}} U_{i-l}.
                                                                            \tag{237}
$$
By (236), $\alpha\lambda_1$ belongs to $\mathcal A$ and reduces to one, and $\alpha\lambda_l$ reduces to zero for all $l\ge2$. Hence every $U_i$ reduces to one.

Construct $r_h(Y)$ for $h=n-1,\ldots,0$ by
$$
 r_h=\alpha\lambda_1+
        \sum_{l=2}^{n-h}
        \frac{\alpha\lambda_l (Y-h-1)_{\underline{l-1}}}
             {r_{h+1}\cdots r_{h+l-1}} .
$$
These belong to $\mathcal A$ and reduce to one. For integers $h<y\le n$ we have $r_h(y)=U_{y-h}(\alpha(y))/U_{y-h-1}(\alpha(y))$. Use downward induction in (237). All terms past $l=y-h$ vanish from the falling factorial. This backward construction gives a single fraction for a ratio whose index varies with the column.

For the column $j$, let $y=n-2j$, ranging over the odd integers from $n$ down to one. For $0\le d\le n$ put
$$
 T_d(Y)=\sum_{l=0}^{n-d}
       [X^l]P(X)^{3d}\,
       \frac{(Y-d)_{\underline l}}{r_d\cdots r_{d+l-1}},
 \qquad
 R_d(Y)=\frac{T_d(Y)}{r_0\cdots r_{d-1}} .
$$
Empty products are one. Again $R_d$ reduces to one. For $y\ge d$, multiplying the two series $P^{\alpha(y)}P^{3d}$ gives
$$
                   R_d(y)=\frac{U_{y-d}(\alpha(y)+3d)}{U_y(\alpha(y))}.
$$

### Reducing only after extracting the Vandermonde factor

In the original coefficients
$$
 i!\,8^i v_{j,i}=\gamma_{j,i} U_i(b-3j-3i),\qquad
 \gamma_{j,i}=27^i\prod_{r=0}^{3i-1}\frac{B-12j-4r}{B-12j-2r}.
$$
For $i=y-d$ the exponent becomes $\alpha(y)+3d$. Furthermore the ratio $\gamma_{j,y-d}/\gamma_{j,y}$ at $y\ge d$ is the value of
$$
       G_d(Y)=27^{-d}\prod_{r=1}^{3d}
                  \frac{B-6n+2r}{B-6(n+Y)+4r}.
$$
This is another element of $\mathcal A$ reducing to one. Write $d_t=[X^t]D_0(X)$, so $d_0=1$. Divide column $j$ of $M$ by $v_{j,y}$ and row $k$ by $8^k$. The resulting entry is the value at $y$ of
$$
 F_k(Y)=\sum_{t=0}^{n-k}d_t8^t (Y)_{\underline{k+t}}G_{k+t}(Y)R_{k+t}(Y).
                                                                            \tag{238}
$$
Indeed for $d=k+t\le y$ this is the ratio just computed including the factorials, and for $d>y$ the falling factorial supplies exactly the required zero. Thus $F_k$ reduces to $(Y)_{\underline k}$.

Clear the denominators of all $F_k$ by one polynomial reducing to one. This multiplies the determinant of the evaluations by a unit at two. Each resulting polynomial is $(Y)_{\underline k}+2g_k(Y)$ with $g_k\in\mathbb Z_{(2)}[Y]$. Replace each $g_k$ by its remainder modulo the monic product of the $Y-y$ over the nodes. The new coefficient matrix in powers $0,\ldots,a$ is triangular with diagonal one modulo two. The determinant of the evaluations is therefore the Vandermonde determinant times a unit at two. This step is [formalized for arbitrary size](QuarterDet.lean) in `perturbed`.

The Vandermonde valuation is $\sum_{i=0}^a(i+v_2(i!))=\sum_{j=0}^a v_2((n-2j)!)$, by separating even and odd factors of $(2i+1)!$. Also $v_2(v_{j,y})=-3y-v_2(y!)$ by the formula for $\gamma$ and (237). Restoring the row and column factors gives $-3(\sum_j(n-2j)-\sum_k k)$ as asserted in (235).

## From a failure to a small matrix

Take $p>300C$ regular. Use [the first differing digit](first-cut.md#measuring-the-surviving-columns) for two divisors with the same reductions, or [the two padded comparisons](concentration.md#two-comparisons-in-order) for a single orbit. Multiplicities away from the cusps are invariant by [the reduction theorem](../cyclotomic-reduction/exponent-orbits.md), so the torus clusters have size at most $g$. In the permutation case compare first with the transposition of the two smaller cusp counts, and use the transposition of the two larger only if the first comparison succeeds. The conclusions for the point field then follow by [the free action argument](orbit-lift.md#consequences-for-the-point-field).

Suppose the relevant comparison fails. Let $K$ count the cusp reductions before padding. For the torus nodes write $s_x$ for the multiplicity and set
$$
          U=\sum_{x\notin\mathbb F_p}(2s_x-7)_+
                     +\sum_{x\in\mathbb F_p}(s_x-6)_+ .
$$
Then
$$
                             U+3K/2+5>p .                                   \tag{239}
$$
Indeed otherwise use [(170)](concentration.md#two-comparisons-in-order) with $k=N=3$. These costs include any omitted arguments. For uniqueness without padding the direct root count with $K$ in place of $3K/2$ already works. The moment $F_3=W_{-3}$ would be identically zero as a rational function. [Descending through the lower moments](fourth-lift.md#a-comparison-in-terms-of-the-reductions) would contradict the first difference. In particular this rational function is nonzero even if a better pole count becomes available.

Inequality (239) shows that $\sum_x(2s_x-U_x)<2C+4$, where $U_x$ is the summand of $U$. If the proposed bounds away from the standard and equal-coordinate nodes fail, take the entire joint orbit under permutations and Frobenius of a node violating them. It consists of $6f$ nodes, and each saves at least seven. This proves (234) once failures under the proposed bounds are excluded.

Now impose those bounds. Let $H_0$ be the multiplicity of each sixth root and $M_0$ the remaining torus mass, so $2H_0+M_0+K=d$. The only possible torus poles apart from the pair are at the equal-coordinate triple. If $p\equiv1\bmod6$ or $H_0<4$, the torus cost is at most $d-K$, contradicting (239) since $3d/2+5<p$. Otherwise $U\le 4H_0-14+M_0$ and hence
$$
                           K+2M_0<4C-20 .
$$
Replace $H_0$ by the effective length $h$, one plus the largest occupied index of the first difference at either sixth root, zero when absent. Both lengths agree by Frobenius. Even with padding the cusp costs sum to at most $2K$. The nonzero $F_3$ has degree allowance two at infinity, so $h<4$ is impossible since $2K+M_0+2<p-2$. The same root count gives
$$
 p\le 4h+2K+M_0-10,\qquad \lambda=4h-p,\qquad
                        -8C\le\lambda\le 2C-1.                              \tag{240}
$$
Here the lower bound uses $2K+M_0<8C$ and the upper one uses $h\le H_0$.

Use $Z=(u-w')/(u-w)$ and set
$$
 m=4C+1,\quad D_0(t)=(1-t^2)^m,\quad D(Z)=D_0(Z^3),\quad
 B=\lambda-16,\quad b_* = h-4=(p+B)/4.
$$
The three cusp parameters have $Z^3=1$ and the equal-coordinate triple has $Z^3=-1$, by evaluation at $1/2$ and rotation. Thus $D$ clears all costs other than the pair, including omitted arguments and an extra factor at each cusp. In particular the denominator is independent of the individual multiplicities.

Apply [the two-end identity (165)](half-window.md#the-common-series-at-the-pair) with this enlarged $D$. In the notation there $L=2b_*+3$ and
$$
           Z^{L-2}D(Z)F_{\rm norm}(Z)=(1-Z^{p+1})Q(Z),\qquad
                     \deg Q=6m+\lambda-13,\quad Q(0)\ne0 .
$$
Take
$$
              a=2m+\lfloor(\lambda-13)/3\rfloor,\qquad n=2a+1 .
$$
We have $0\le a$, $a+1\le9C$, $2m\le n\le18C$, and $|B|\le9C$. In particular $3n<b_*$, $3n<2b_*<p$, $6n+4<p$ and $|B|+12n<p$. Therefore the derivation of (166)–(167) applies through every index used here. To recall the precision argument, the pair at zero contributes columns with lag $2i$ from index $h-1-i$, followed by steps of three. At multiples of three only $i=3j$ enters. Dividing a column by its leading coefficient gives the series $V_j$ above, by (71) with $b_*-3j$ in place of the derivative index. The falling factorials are units since $3(j+l)<b_*$ for $2j+l\le n$. All other contributions are regular at zero before multiplication by $Z^{L-2}$, with $L-2>3n$. The factor $1-Z^{p+1}$ has no effect at these orders. Thus
$$
             \sum_{r=0}^a Q_{3r} t^r
             \equiv D_0(t)\sum_{j=0}^a c_j V_j(t)\pmod{t^{n+1}},
                         \qquad c_0\ne0 .                                   \tag{241}
$$
The matrix on powers $a+1,\ldots,n$ in reverse order is exactly $M$ of (235). **Failure forces $p$ to divide its numerator.**

## Height and number of exceptional primes

Here are coarse bounds with explicit constants. Write $T=300C$. A common denominator for the entries is
$$
      L_0=3^{3n}(5n)!\,4^n n!\prod_{r=0}^{3n-1}|B-2r|.
$$
In a product of coefficients of $H$ of total index at most $n$, the factorials $(3i+2)!$ for the positive indices have arguments summing to at most $5n$, and their product divides $(5n)!$. The generalized binomial coefficient in the series power uses a denominator dividing $4^n n!$. The remaining factor follows by expressing the prefactor in $v_{j,i}$ as $27^i$ times the ratio of odd products in $\gamma_{j,i}$. The denominator indices start at $6j$ and stop before $6j+3i\le3n$. Every factor of $L_0$ is supported below $p$ and $L_0\le T^{13n}$.

For the size bound the coefficient norm of $\mathcal D$ applied to a polynomial of degree $l$ is at most $2l$ times its sum of absolute coefficients. Thus $|E^{(r)}(0)|\le4^r r!$ by iteration from $u$. Hence $|[X^i]H|\le 2048^i\le T^i$ for $i\ge1$. The ordered compositions in expanding the series power number at most $2^n$ in any coefficient. The absolute value of each generalized binomial is at most $T^n$ since all its numerator factors have absolute value $\le |B|/4+4n<T$. Thus the series coefficient costs at most $T^{3n}$. The odd-product ratio has at most $3n$ numerator factors of absolute value at most $|B|+12n<T$ and its denominator has absolute value at least one. Including $27^i$ costs at most $T^{4n}$. The sum of absolute coefficients of $D_0$ is $2^m\le T^n$. Consequently the integer entries of $L_0 M$ have absolute value at most $T^{21n}$ and
$$
           1\le |\det(L_0 M)|\le(a+1)!\,T^{21n(a+1)}
                                     \le T^{5000 C^2}.                       \tag{242}
$$
The lower bound follows from (235). This proves (233). For each of at most $10C$ candidate integers $\lambda$ in (240) use only the odd ones. Form the corresponding nonzero integer in (242) and take its prime divisors above $T$. There are at most $5000C^2$ per integer, proving the second bound. To get the density assertion for $p\le X$ use the common $C=\lfloor X^\alpha\rfloor$ and discard also the primes $\le300C$. The exceptional count is $O(X^{3\alpha})$, which is $o(X/\log X)$ by the choice of $\alpha$. The [prime number theorem](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf#page=2) then gives the result. No estimate on the fraction of regular primes within the exceptional set is used.

## Verification

Run `python quarter_det.py` with python-flint and assertions enabled. The [script](quarter_det.py) checks 110 positive coefficients of the graph using the differentiation recurrence, verifies the exact valuation for 288 rational determinants and tests 8,120 entries after interpolation in falling factorials. This includes polynomials $D_0$ with arbitrary signed integer coefficients as well as the ones needed above.

[QuarterDet.lean](QuarterDet.lean) proves the remainder and perturbed Vandermonde factorization, nonsingularity for distinct nodes, the weight identity, two parameter shifts and the degree and budget inequalities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/QuarterDet.lean` from `notes/uniform-fermat/lean`. The graph and fraction recurrences, identification of the normalized matrix, valuation computation, determinant height bounds and all arithmetic geometry are outside Lean.
