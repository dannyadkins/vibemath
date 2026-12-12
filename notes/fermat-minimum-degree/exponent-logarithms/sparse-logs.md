# A lower bound for the number of nonzero moments

**Research draft.** Two consequences of the same finite logarithm estimate are as follows. Put $P=p-1=2g$ for a prime $p\ge11$. All moment counts below are over the residue field.

* A nonzero permutation-invariant measure of mass zero on the noncuspidal roots of $\ell(z)=\sum_{i=1}^P z^i/i$ has at least $c\log\log p$ nonzero moments [(46)](moments.md#the-moments), for an absolute $c>0$ and all sufficiently large $p$. No Frobenius or rationality condition is needed. In particular this applies to **every** nonzero difference after correcting the mass by the sixth-root pair and subtracting a scalar multiple of the mass-corrected line. An explicit bound is given below.
* On $X^p+Y^p+Z^p=0$, the noncuspidal reductions of any rational effective divisor of degree through $p-1$ have **zero alternating sum** under the six permutations if the index of irregularity is at most $c'\log\log p$, for an absolute $c'>0$ and all sufficiently large $p$. Thus on each free orbit the three even multiplicities and the three odd multiplicities have equal sums. This assertion uses the [cyclotomic character test](irregular-index.md) and the [dilation bound](two-dilations.md). Full permutation symmetry still requires eliminating the standard representation. At irregularity through two there is a [stronger result](two-dilations.md) at every prime.

The first result concerns the support of a moment vector, leaving the rank problem [(104)](arithmetic.md) open. The bounds here are large. These arguments need independent review.

## A sparse identity

For $a\ge1$ write
$$
 e_a(h)=[T^a]\prod_{j=1}^h(1+T/j),\qquad L_a(z)=\sum_{i=1}^P i^{-a}z^i .
$$
For integers $t\ge1$, $J\ge0$, set
$$
\begin{gathered}
 M=2^t,\quad N=1+(2M-1)t,\quad W=\binom N2,\\
 A=M(NJ+W),\quad B=(2M-1)W,\quad H=\binom{M+B}M,\\
 Z=H(A+MH+1),\qquad \mathcal P(t,J)=12(N+1)(Z+N+2).
\end{gathered}                                                               \tag{203}
$$
Hereafter the coefficient field $K$ is an algebraic closure of $\mathbb F_p$.

**Lemma.** Suppose $p>\mathcal P(t,J)$, $S\subset[1,p-2]$ has size at most $t$ and $a_0=\min S$ satisfies $3a_0\le p-2$. If $Q(0)=0$, $\deg Q\le J$ and
$$
        \sum_{a\in S} c_a k^{-a}+Q(k)=\sum_{a\in S} d_a e_a(k-1)
                         \quad(1\le k\le g),                                  \tag{204}
$$
then $d_{a_0}=0$. The two sets of weights can be unrelated.

Here is the reduction to powers of ordinary logarithms. Multiply by $z^k/k$ and sum, keeping degrees below $g+1$. Since $(-\log(1-z))^{a+1}/(a+1)!$ has coefficient $e_a(k-1)/k$ in degree $k$, we obtain
$$
 \sum_{a\in S} c_a L_{a+1}(z)+R(z)
   \equiv \sum_{a\in S} d_a\frac{\ell(z)^{a+1}}{(a+1)!}
                                  \pmod{z^{g+1}}.                             \tag{205}
$$
The coefficient identity follows by expanding $(1-z)^{-T}$ in both variables through degree below $p$. The rational function $R$ has denominator $(1-z)^J$ and numerator of degree at most $J$, since $Q(k)/k$ is polynomial of degree below $J$. Use powers of $z\,d/dz$ on $z/(1-z)$, and take $R=0$ when $J=0$.

Choose $\lambda_j$ to be the coefficients of a monic degree-$t$ polynomial vanishing at $2^{-a}$ for all $a\in S$. For $0\le j\le t$ take $k=2^j$, $q=M/k$, and sum (205) at $\xi z^q$ for $\xi^k=1$, with weight $\lambda_j$. Then $L_{a+1}$ contributes $k^{-a}L_{a+1}(z^M)$ before weighting, so the left logarithms cancel. In the right powers we have
$$
               \ell(\xi z^q)\equiv\sum_{\eta^q=\xi}\ell(\eta z)\pmod{z^p}
$$
by summing powers. Introduce independent variables $Y_\eta$ for the $M$th roots of unity, with linear forms $l_{q,\xi}=\sum_{\eta^q=\xi}Y_\eta$. Clear denominators by $(1-z^M)^J$. This yields a polynomial
$$
 F(z,Y)=C_0(z)+
      (1-z^M)^J\sum_{j,\xi,a}
            \lambda_j \frac{d_a}{(a+1)!}\, l_{q,\xi}^{a+1},\qquad
                       \deg C_0\le MJ,                                        \tag{206}
$$
vanishing through degree $g$ under $Y_\eta=\ell(\eta z)$. There are at most $N$ terms including the rational correction, since $\sum_j 2^j=2M-1$. Every linear form has exact order $q$ under this substitution.

Suppose $d_{a_0}\ne0$. Put $b_0=a_0+1$. The terms with $q=1$ include powers of degree $b_0$ with nonzero coefficients. Mark $b_0,g+1$ and every order $q(a+1)$ strictly between them. There is a gap between successive marks of length greater than $Z+N$ by (203), since $g+1-b_0\ge(p+1)/6$. Write $R_*$ for its right endpoint. Discard powers of order at least $R_*$. We still have
$$
                 F(z,\ell(\eta z))\equiv 0\pmod {z^{R_*}},                    \tag{207}
$$
now using $F$ for the retained polynomial. All retained powers have order strictly less than $R_*-Z-N$. Their exponents are at most $g$.

The retained polynomial is nonzero formally. In degree $b_0$ choose the largest retained $q$ with nonzero coefficient. If $q=1$ use a pure power. For $q>1$ take two roots $\eta,\eta'$ in one subset with quotient of order $q$. The monomial $Y_\eta^{b_0-1}Y_{\eta'}$ occurs there with coefficient multiplier $b_0\ne0$ and cannot occur in any smaller subset. This also explains why the indices start at one in (204).

## Small polynomials in logarithms

Work first with independent variables in $K(z,Y)$ and the derivation
$$
              Dz=1,\qquad DY_\eta=\frac{\eta}{1-\eta z}.
$$
After substitution $\sigma:Y_\eta\mapsto\ell(\eta z)$, differentiation agrees through degree below $p-1$ since the omitted term in the derivative series starts in degree $p-1$. Thus for a polynomial $U$,
$$
                 \sigma(D^iU)\equiv (d/dz)^i\sigma(U)\pmod {z^{p-i}}
                          \quad (0\le i<p).                                  \tag{208}
$$
All denominators from the derivation are units at zero.

We use the following elementary constant test. A polynomial in $Y$ of total degree below $p$, whose coefficients are rational functions in $z$ of numerator and denominator degrees below $p$, is in $K$ if its derivative is zero. Indeed the highest-degree coefficients have zero ordinary derivative, hence are constants by the degree bounds. If the top part is $U_b$ of degree $b>0$, the degree $b-1$ equation is
$$
         \partial_z U_{b-1}=-\sum_\eta \frac{\eta}{1-\eta z}
                                              \partial_{Y_\eta}U_b .
$$
Ordinary derivatives have zero residue at every pole. Taking residues separately forces every partial derivative of $U_b$ to vanish, impossible. The same test holds for a quotient of two polynomials of $z$-degree and total $Y$-degree below $p$. Cancel common factors, work over $K(z)[Y]$ and use coprimality. Each factor divides its own derivative, hence the derivative is a scalar in $K(z)$ times that factor. Divide each factor by a highest-degree coefficient to get a polynomial with zero derivative. The preceding test applies to the normalized coefficients, which are ratios of coefficients of the original reduced polynomials. Thus the quotient belongs to $K(z)$, and its degree bound makes it constant. In taking gcds one can first cancel in $K[z,Y]$, so degrees do not increase.

**Order estimate.** If $U\ne0$ has $z$-degree at most $A$ and total $Y$-degree at most $B$, then
$$
                             \operatorname{ord}_0\sigma(U)<Z.                 \tag{209}
$$
Use the $H$ monomials in $Y$ of degree at most $B$. The span over $K(z)$ of $U,DU,\ldots$ has a basis of the first $h\le H$ rows, since the first dependence gives stability under $D$ by the product rule. Multiplying row $i$ by $(1-z^M)^i$ gives polynomial coefficients of $z$-degree at most $A+Mi$, by induction. Every maximal minor has degree at most
$$
                     C=hA+M h(h-1)/2,\qquad C+h\le Z<p.
$$
Choose a nonzero row combination with least possible leading monomial for a graded monomial order, normalized to leading coefficient one. Its coefficients have numerator and denominator degrees at most $C$ by the pivot minors, taking columns from largest to smallest. Its derivative is in the same span and has strictly smaller leading monomial if nonzero. Thus the combination is constant by the constant test, so the span contains one. Clearing the pivot determinant expresses a nonzero polynomial of degree at most $C$ as a polynomial combination of the cleared rows. If $\sigma(U)$ had order at least $Z$, every row would have order at least $Z-h+1>C$ after substitution by (208), a contradiction.

## Allowing large powers

Write the retained (206) as $\sum_{i=1}^v f_i$ with $v\le N$, taking only nonzero summands. Write $f_i=C_i(z)u_i$, where $u_i=l_i^{b_i}$ is a power of one of the linear forms or $u_i=1$ for the correction, and $\deg C_i\le MJ$. All $b_i\le g$. Form the matrix of rows $(D^k f_i)_i$, $k=0,1,\ldots$, over $K(z,Y)$. As above its first $h\le v$ rows are a basis of a stable space. Every entry of its reduced row echelon basis is killed by $D$, since differentiation leaves the span stable and kills the identity in the pivot columns.

We check that these entries are actually in $K$. Put
$$
                        Q_*=(1-z^M)\prod_{q,\xi} l_{q,\xi}
$$
using all $2M-1$ forms. Clear row $k$ by $Q_*^k$ and divide column $i$ by $u_i$. The entries become polynomials of bidegrees at most
$$
                        (MJ+Mk,(2M-1)k).
$$
Indeed for a normalized entry $V=Q_*^k D^k f_i/u_i$ the next is
$$
          Q_*DV-k(DQ_*)V+Q_*\frac{Du_i}{u_i}V ,
$$
and all denominators cancel. The maximal minors have bidegrees at most $(A,B)$. Reversing the column divisions, a nonzero echelon entry at a pivot row $i$ and column $j$ is
$$
                           \frac{u_j}{u_i}\frac{\Delta'}{\Delta}              \tag{210}
$$
for such minors, up to sign. In particular the entry itself has both degrees below $p$ in numerator and denominator since $B+g<p$. It is constant by the quotient test.

Some echelon row has nonzero sum $c$ since the sum of the initial row is the nonzero formal polynomial $F$. Let $i$ denote its pivot. Apply the adjugate of the pivot matrix of the cleared and column-divided rows, then restore the original columns. Summing over columns gives
$$
            c\,\Delta\, u_i=\sum_{k=0}^{h-1} V_k Q_*^k D^k F                  \tag{211}
$$
for polynomials $V_k(z,Y)$. Here $\Delta$ is a nonzero pivot determinant of the column-divided matrix. By (209) the substituted left side has order less than $Z+\operatorname{ord}_0\sigma(u_i)<R_*-N$. By (207)–(208) the right side has order at least $R_*-h+1$. This contradiction proves the lemma.

## Consequence for the orbit problem

Let $m$ be a permutation-invariant measure of mass zero on the noncuspidal roots. By [(93)](cauchy.md#inverting-the-derivative), its Cauchy numerator satisfies
$$
 U(z)=\ell(z)\sum_y\frac{m_y}{z-y}
     =\sum_{\substack{2\le s<P\\s\ {\rm even}}}
                      c_s L_s(z)/z,\qquad c_s=(p-s)A_{p-s}.
$$
It obeys $U(1-z)=-U(z)$ and $z^{p-2}U(1/z)=U(z)$ by the [permutation formulas](irregular-index.md#comparing-the-three-charts). For $1\le k\le P$,
$$
 [z^{k-1}]\frac{L_s(1-z)}{1-z}
 =\sum_{i=1}^P i^{-s}\prod_{j=1}^{k-1}(1-i/j)
 =-e_s(k-1).
$$
The last equality uses power sums and even $s$. Hence
$$
                    \sum c_s k^{-s}=\sum c_s e_s(k-1).                        \tag{212}
$$
If $m\ne0$, then $U\ne0$ by the simple fractions. For $a_0$ the least supported $s$, (212) gives vanishing to order at least $a_0$ at zero, hence also at one and at infinity as a section of degree $p-2$. Therefore $3a_0\le p-2$. Applying (204) with $J=0$ proves the explicit assertion
$$
            p>\mathcal P(t,0)\quad\Longrightarrow\quad
                    \#\{j:A_j\ne0\}>t\quad(m\ne0).                            \tag{213}
$$
In particular one may remove any $t$ ordinary moment coordinates and still distinguish mass-zero permutation-invariant measures. This holds for arbitrary weights over $K$, including after subtracting the two known controls when the mass is adjusted to zero. At indices invisible in [(95)](lifted.md) we count the actual moments $A_j$, with no division by a Bernoulli number.

## Consequence for the alternating sum

Let $r$ be the number of missing indices $I$ of [the character test](irregular-index.md). For $r\ge1$ set
$$
                   t=r+1,\qquad M=2^t,\qquad J=4M(r+1)(M+1).
$$
Suppose $p>\mathcal P(t,J)$. If the alternating sum of the noncuspidal multiplicities is nonzero, take a failing full chart and write $d$ for the noncuspidal count. By [(197)](two-dilations.md) and $p>2(M+1)$,
$$
                   p<(M+1)(2dM(r+1)+1),\qquad p<Jd.
$$
Thus the maximum loss $L=\max_c\lfloor c/(p-c)\rfloor$ over cusp counts $c$ is at most $J$ since $c+d\le P$. Also $L\le g-1$ since $d\ge1$.

The [cyclic sum](two-dilations.md#removing-the-linear-character) of the signed numerators is the numerator $V$ of the alternating sum, hence nonzero. Put $n=p-2$. We have
$$
 V=\sum_{a\in I\cup\{1\}} c_a G_a+P_0,\qquad
       \deg P_0<L,\qquad V(1-z)=V(z),\qquad z^nV(1/z)=-V(z).
$$
In particular $\deg V\ge n/2$ by the last identity. Thus some $c_a$ is nonzero and $\deg V=n-a_0$ for the least such $a_0$ by [(88)](irregular-index.md#inverting-the-missing-moments). The two symmetries again give $3a_0\le n$.

Read the coefficients at $z^{k-1}$ of $(1-z)^n V(1/(1-z))=z^n V(1/z)$ for $1\le k\le g$. By the [two coefficient identities](period-shift.md#a-relation-on-an-interval) this gives
$$
      \sum c_a k^{-a}+Q(k)=\sum c_a e_a(k-1),\qquad
      Q(k)=\sum_{j<L} [z^j]P_0\binom{k+j}{j+1}.
$$
Indeed the error contributes only on the left, with coefficient from $(1-z)^{p-2-j}$. Thus $Q(0)=0$ and $\deg Q\le J$. This contradicts (204). The alternating sum vanishes as an integer too. On free orbits the absolute difference is bounded by $p-1$, and a transposition in the stabilizer makes the sum zero automatically. At a sixth root, the two multiplicities agree modulo $p$ after canceling the factor three and therefore agree as integers. For $r=0$ use [regular-prime symmetry](../cyclotomic-reduction/exponent-orbits.md).

Finally $\log\mathcal P(t,J)=O(t2^t)$ in both applications. Indeed $N,W,A,B,J$ are bounded by $2^{O(t)}$ and $\log H\le M\log(M+B)$. Taking $t$ a sufficiently small positive multiple of $\log\log p$ gives both asymptotic forms stated above.

## Checks

Run `python sparse_logs.py` with python-flint and assertions enabled. The [script](sparse_logs.py) checks the reversed and reflected coefficient formulas, the series in (205) and both parity dimensions at the primes from 11 through 199. It verifies (212) on 660 geometric basis numerators and checks 246 substitutions at $p=193$ for $1\le t\le6$. For perspective $\mathcal P(t,0)$ has 7, 24, 62 and 150 decimal digits for $t=1,2,3,4$. The finite tests check identities independently of the large-prime bound.

Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SparseLogs.lean` from `notes/uniform-fermat/lean`. [SparseLogs.lean](SparseLogs.lean) checks the stable-space echelon implication, summation after column restoration, normalized recursion, and degree, gap and loss inequalities. The differential argument over the rational function field, arithmetic applications and full results are outside Lean.
