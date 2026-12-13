# Sparse cyclotomic units and the three cusps

**Research draft.** There are two known solutions of the [arithmetic rank problem](lifted.md#controls-and-the-rank-question), the distinguished line and the sixth-root pair. We prove a uniform exclusion of additional solutions expressible with a bounded number of cyclotomic differences, allowing **arbitrary indices depending on the prime**. In fact the number of terms in any additional solution is at least of order
$$
                         \sqrt{\log p/\log\log p}.
$$
This is a restriction on the multiplicative Fourier transform of the unit coordinates. The [earlier sparsity bound](sparse-logs.md) concerns the original moment coordinates. Neither bound by itself proves the desired full rank. The new proof uses the three cusps, a Wronskian, an auxiliary polynomial and a final count of primitive roots. It needs independent review.

## Statement over the residue field

Let $p\ge11$ be prime, $k=\overline{\mathbb F}_p$, $g=(p-1)/2$ and $\ell(x)=\sum_{i=1}^{p-1}x^i/i$. Let $\mu$ be a $k$-valued measure on the roots of $\ell$ outside $0,1$, invariant under $y\mapsto1-y$ and $y\mapsto1/y$. Denote by $L$ the multiplicities of the noncuspidal roots in $\ell$ and by $G$ the measure of weight one at each root of $x^2-x+1$. Write $A_j(\mu)$ for [the moments](moments.md#the-moments). Consider any solution of
$$
 A_{p-s}(\mu)=\frac{B_s}{s}\,Y_{p-s},\qquad
 Y_{p-s}=\sum_{i=1}^r c_i a_i^s,\qquad
                 s=2,4,\ldots,p-3,\quad 1\le a_i\le g,\quad c_i\in k .       \tag{264}
$$
Here $B_s$ is the Bernoulli number. There is **no division by $B_s$**. There is no regularity, rationality or Frobenius hypothesis. The two controls are
$$
             Y_{p-s}(L)=1,\qquad Y_{p-s}(G)=-(2^s-1)(3^s-1).
$$
These follow by [(46)](moments.md#the-moments) or the [unit evaluations](lifted.md#controls-and-the-rank-question). For $L$ use the reduction of the line polynomial given there.

**Theorem.** With $r\ge1$, if $p$ satisfies (265) below, then
$$
                 (\mu,Y)\in\operatorname{span}_k\{(L,Y(L)),(G,Y(G))\}.
$$
Thus a proof of a short expression for the global units of all low-degree divisors in [(95)](lifted.md) would suffice for the multiplicity step. We do not know such a proof. The statement applies also to the difference after subtracting any combination of the two controls. Expressions with repeated indices or zero coefficients are allowed. In the arithmetic setting, the character $s$ projection of $1-\zeta^a$ is $a^s C_s$ modulo $p$, explaining the term count. A rational factor in the unit is immaterial for these projections.

For explicit parameters put
$$
 \begin{gathered}
 h=r+1,\quad b=2h+2,\quad d=2h+3,\quad L_*=64 b^2,\quad K=(L_*+1)^b,\\
 C=(8h)^h,\quad B=20 K^2,\quad J=32 C(d+1),\quad N=2JB\,3^d,\\
                         p>100(N+1)^{6(d+1)} .                                \tag{265}
 \end{gathered}
$$
The log of the right side is $O(r^2\log(2r))$, giving the asymptotic statement. We separate the analytic argument into three parts.

## The local condition and a small support test

Subtract $(\sum c_i)L$ with its unit vector. Keep the notation $\mu,Y$ for this adjusted solution. We have at most $h$ terms, which we pad to $h$, with $\sum c_i=0$. Let $\lambda=\sum \mu_y$, $\nu=|\operatorname{supp}\mu|$, and put
$$
  D(x)=\sum_y\mu_y\frac{x}{x-y},\qquad J_a(x)=\frac a2\frac{x^a+1}{x^a-1}.
$$
The poles of $D$ are precisely the $\nu$ support points and are simple. It is regular at infinity. The three cusp formulas are
$$
 \begin{aligned}
 D(x)&=\lambda/2-\sum c_i J_{a_i}(x)+O((x-1)^{p-2}) &&(x\to1),\\
 D(x)&=-\frac{x}{1-x}D(1-x),\\
 D(x)&=\lambda+\frac1{x-1}D(1-1/x).
 \end{aligned}                                                              \tag{266}
$$
The last two follow by permutation symmetry and $D(1/x)=\lambda-D(x)$. For the first put $x=\exp(t)$. The logarithmic derivative in (46) is $D(\exp t)$ by inversion symmetry. Its constant term is $\lambda/2$ and its nonconstant part is odd. At $t^{s-1}$ its coefficient is $-A_{p-s}/(s-1)!$. Also $J_a(\exp t)=1/t+\sum a^s B_s t^{s-1}/s!$ through degree $p-3$ with $s$ as in (264), and the poles cancel. These Laurent calculations need the exponential through degree at most $p-1$. This proves (266).

Suppose first that $\nu<p/(8C)$. There is an integer $1\le n\le C$ such that the least absolute representatives of $na_i$ modulo $p$ have absolute values $b_i\le p/(8h)$. Use the $C+1$ vectors of fractional parts of $j(a_1,\ldots,a_h)/p$, $0\le j\le C$, dividing the unit cube into $C$ boxes of side $1/(8h)$. All $b_i$ are positive. Apply the same expansion at one, now with $x$ replaced by $x^n$. Since the exponents $s$ are even,
$$
               n(D(x^n)-\lambda/2)+\sum c_i J_{b_i}(x)=0                     \tag{267}
$$
holds through order $p-3$. It holds **identically**, because the left side is regular at infinity with total finite pole order at most $n\nu+\sum b_i\le p/4$.

Every pole set on the right after moving the sum is a union of complete sets of primitive roots of unity of orders prime to $p$. Indeed the residue of $J_b$ at $\xi$ with $\xi^b=1$ is $\xi$, so cancellation depends only on the order. Taking $n$th powers of the poles gives exactly the support of $\mu$. The image of the primitive roots of order $q$ is the full set of primitive roots of order $q/\gcd(n,q)$, by surjectivity of reduction on unit groups to a divisor of the modulus. Thus the support is itself such a union.

For the distinct orders $q$ present, the sum of all support points is both $\nu/2$ by $y\mapsto1-y$ and $\sum_q\mu_{\rm ar}(q)$ by inclusion-exclusion, using the ordinary Möbius function. Hence
$$
                      \sum_q(\varphi(q)-2\mu_{\rm ar}(q))=0\bmod p .
$$
The integer on the left has absolute value at most $3\nu<p$. Every summand is nonnegative since $q\ne1$ and for $q=2$ it is three. Equality requires $\varphi(q)=2$ and $\mu_{\rm ar}(q)=1$, hence $q=6$. By symmetry $\mu$ is a multiple of $G$.

The same holds for the adjusted unit vector. In fact subtract the matching multiple of $G$. At most $h+4$ distinct indices remain, using $1,2,3,6$ for the pair. The first $h+4$ even Bernoulli numbers are nonzero modulo $p$ under (265). For an elementary size bound, $(s+1)! B_s$ is integral by the Bernoulli recurrence and $|B_s|\le s!$ in the ordinary absolute value by the recurrence for the reciprocal of $(e^t-1)/t$, using $\sum_{j\ge1}1/(j+1)!<1$. Nonvanishing in characteristic zero at positive even indices follows for example by the recurrence of $t\cot t$. Thus $p$ exceeds the nonzero integer numerators for $s\le2h+8$. Now (264) gives a Vandermonde system on the distinct nonzero squares of the indices. All coefficients vanish. It remains to force the small support bound.

## Three high orders force a relation over $p$th powers

Write $X=x^p$ and use $k(X)$ as field of constants for ordinary differentiation. A monomial will mean $x^u(1-x)^v$ with integer exponents. Let $F_l$ be the $k(X)$-span of products of the $b$ generators
$$
                    x,\ 1-x,\ x^{a_i},\ (1-x)^{a_i}\quad (1\le i\le h)
$$
with exponent between zero and $l$ on each. Its dimension $f_l$ is at most $(l+1)^b$. Some $1\le l\le L_*$ has $f_l\le4f_{l-1}/3$, since $(4/3)^{L_*}>(L_*+1)^b$ (use $(4/3)^4>3$ and $3^{16b}>64b^2+1$). Fix such an $l$ and put $F=F_l$, $q=f_l\le K$, $q'=f_{l-1}$. We claim
$$
                              F\cap DF\ne0                                  \tag{268}
$$
when $D\ne0$.

We give the Wronskian details because a large index $a_i$ can be comparable to $p$. A subspace of $k(x)$ over $k(X)$ has a basis with distinct orders modulo $p$ at any specified place. Such a basis for a subspace can be extended retaining that property. Indeed expand in $1,t,\ldots,t^{p-1}$ over $k(t^p)$ for local coordinate $t=x-c$ or $1/x$. Select a vector, using the term of least order as pivot. Eliminate that entire coordinate from the remaining vectors and continue, starting with the smaller space. For a list $f$ of length $q$ in such a basis the ordinary Wronskian in $t$ has order exactly
$$
                          \sum_i\operatorname{ord} f_i-\binom q2
$$
by the Vandermonde determinant of the initial powers in falling factorials. Thus a list of length at most $p$ is independent over $k(X)$ if and only if its Wronskian is nonzero, using change of basis in the constants.

Suppose (268) fails. For a basis $f$ of $F$ consider the nonzero rational expression
$$
                     W=\frac{\operatorname{Wr}(f,Df)}
                                     {\operatorname{Wr}(f)^2} .
$$
It is independent of the basis. The local expressions $W_t$ using $t$ instead of $x$ satisfy $W_t=W_x(dx/dt)^{q^2}$ by triangular change of differential operators. Hence their orders sum to $-2q^2$.

Away from $0,1,\infty$ we can use a single monomial basis. There $\operatorname{Wr}(f)$ has at most $\binom q2$ zeros counted with multiplicity, since after extracting the monomials and multiplying row $j$ by $(x(1-x))^j$ each entry is a polynomial of degree at most $j$ for $j=0,\ldots,q-1$. The numerator has total pole order at most $2q\nu$ there. At each simple pole of $D$ multiply **all** the functions in its Wronskian by a local parameter. This makes them regular and multiplies the determinant by exactly the $2q$th power of the parameter by the product rule.

At each cusp (266) supplies an approximation $D=A/B_0+O(t^{p-2})$ with $A,B_0\in F_1$, $B_0\ne0$. At one clear the denominators $x^{a_i}-1$. At zero use $(1-x)^{a_i}-1$ and $1-x$. At infinity use $(x-1)^{a_i}-x^{a_i}$ and $x-1$, with the signs adjusted for the generators $1-x$. Each term after clearing uses each generator at most once. Start a local basis of $F$ with a basis of $B_0 F_{l-1}$ and extend as above. For each of these $q'$ initial vectors $f_i$ one may subtract $(A/B_0) f_i\in F$ from $D f_i$ inside the numerator Wronskian. This raises the available initial order by $p-2$ relative to $f_i$. Using the exact order in the denominator therefore gives
$$
                    \operatorname{ord} W_t\ge q'(p-2)-q^2 .
$$
Adding the three bounds forces
$$
              3q'(p-2)\le 2q\nu+2\binom q2+q^2 .
$$
This contradicts $4q'\ge3q$, $\nu\le p$ and $p>100K$. This proves (268).

### A denominator of controlled complexity

For an integer $m\ge1$ let $V_m$ be the **$k$-span** of
$$
         x^j X^u \prod_{i=1}^h x^{a_i v_i}(1-x)^{a_i w_i},
          \qquad 0\le j\le m^2,\quad 0\le u,v_i,w_i\le m .
$$
There is a nonzero polynomial $B_1\in V_B$ vanishing at every pole of $D$. To see this, take the monomial basis of $F$ from its defining box, reducing the two actual exponents of each monomial to $0,\ldots,p-1$ by removing powers of $X,1-X$. By (268) the combined list $f,Df$ is dependent. Choose a minimal dependence. Clear the common denominator of $D$ in every entry. The polynomials have degree at most $3p$, since $D$ is regular at infinity and $\nu\le p$. Use Wronskian minors on one fewer rows than the length of this list. The signed maximal minors give a relation, are nonzero by minimality and have degree at most $6Kp$. Their ratios are in $k(X)$ because a dependence over $k(X)$ exists and the kernel of these rows is one-dimensional over $k(x)$. Divide the minors by their common polynomial gcd. They now belong to $k[X]$ with $X$-degrees at most $6K$. Indeed the orders of two minors at any finite point differ by a multiple of $p$, so after cancellation all orders are multiples of $p$.

There are terms of both types and the sum of the coefficients of $D$ times their monomials is nonzero by independence of $f$. After undoing the common denominator it must vanish at all poles of $D$. Multiply by $X^{lh}(1-X)^{lh}$ to restore the original monomial representatives with polynomial coefficients in $X$, since each unreduced exponent is at most $l(1+hg)$, of quotient at most $lh$ on division by $p$. The resulting $X$-degrees are at most $6K+2lh$. The extra factors $x^i(1-x)^j$ for $i,j\le l$ have degree at most $2l$. This gives the promised $B_1$ since $B=20K^2$.

## A sparse zero estimate for the finite logarithm

We prove that any nonzero $B_1\in V_B$ has fewer than $p/(8C)$ common roots with $\ell$ outside $0,1$. We first need independence with respect to powers of $\ell$. Write $H=(N+1)^{d+1}$, so $p>100H^6$.

### Independence

Let $f_1,\ldots,f_q$ be any monomials independent over $k(X)$, now with $q\le(N+1)^d$. Then
$$
                  f_i\ell^j\quad (1\le i\le q,\ 0\le j\le N)                \tag{269}
$$
are independent over $k(X)$. Again the exponents on the monomials can be arbitrary.

Use the derivation $\delta=x(1-x)\partial_x$. Its Wronskian is equivalent to the ordinary one. We have
$$
       \delta\ell=x-X,\qquad \delta f_i/f_i=u_i(1-x)-v_i x
                       \quad\text{for }f_i=x^{u_i}(1-x)^{v_i}.
$$
For polynomial degree estimates use a formal variable $z$ evaluated at $x$, with coefficients in $k(X)$ and $\delta z=z(1-z)$. In degrees strictly below $p$ evaluation on polynomials is injective because $x$ has degree $p$ over $k(X)$.

Suppose $m\le N$ is the first positive failing power. For some nonzero coefficient list $\alpha_i\in k(X)$ the element $\sum_i\alpha_i f_i\ell^m$ belongs to the span through power $m-1$. In the square Wronskian of this earlier list, replace a column $f_i\ell^{m-1}$ with $f_j\ell^m$, where $\alpha_i\ne0$ is fixed. The ratio of the resulting determinant to the original is
$$
                    m\ell\,\mathbf1_{j=i}
                         +\frac{f_j}{f_i}\frac{P_j(x)}{Q(x)},                \tag{270}
$$
with $\deg_z P_j,\deg_z Q\le H^2$ and $Q(x)\ne0$.

Indeed in column $f_a\ell^s$ subtract the lower powers with binomial coefficients to use the derivatives of $f_a(\ell-L)^s$ evaluated at $L=\ell$ **after** differentiation with $L$ treated as constant. This is a triangular column operation. After extracting $f_a$, row $t$ has degree at most $t$ in $z$, by the two derivative formulas. This gives the common denominator determinant. In the replacing column use the same expansion of $\ell^m$ in powers of $\ell-L$. Terms through $m-2$ duplicate existing columns. The term at $m-1$ duplicates one unless $j=i$, in which case it restores the determinant multiplied by $m\ell$. The remaining term gives the displayed numerator with the changed monomial factor. The determinants have size $mq\le H$.

Sum (270) against $\alpha_j$. The result belongs to $k(X)$ since it is a coordinate of an element of the earlier span. Thus upon dividing by $m\alpha_i\ne0$ we obtain
$$
             \ell=\gamma+\sum_{j=1}^q g_j R_j(x),\qquad
     g_j=f_j/f_i,\quad \gamma\in k(X),\quad R_j=P_j^*/Q                      \tag{271}
$$
with the same degree bound. Differentiating by $\delta$ gives $x-X=\sum g_j S_j(x)$, where $S_j=\delta R_j+(\delta g_j/g_j)R_j$. The common denominator $Q^2$ leaves numerator degrees at most $2H^2+1$.

Choose a subset of the $g_j S_j(x)$ forming a basis over $k(X)$ for their span and express $x-X$ in that basis. Retain only the nonzero coefficients $\eta_j$ in the expression. For each retained index the monomial $g_j$ itself is the value of a rational function of $z$ of numerator and denominator degrees at most $5H^3$. Indeed multiply the identity by $Q^2$, use the square $\delta$-Wronskian on the retained list and replace the indicated column by $(x-X)Q^2$. The determinant ratio equals $\eta_j$ and also equals $1/g_j$ times a ratio of polynomials in $z$. After removing monomials the entries have degrees at most $2H^2+1+q$, and there are at most $q\le H$ columns. This gives the asserted bound since $\eta_j$ is a nonzero constant for $\delta$.

Consequently $\sum\eta_j g_j R_j(x)$ over the retained indices is represented by a rational function $A(z)$ of numerator and denominator degrees at most $7H^4$, allowing the product of all denominators. Its $\delta$-derivative at $x$ is $x-X$ by construction. Clearing denominators in
$$
                            z(1-z)A'(z)=z-X
$$
uses degree at most $14H^4+1<p$. Hence this is an identity over $k(X)$ in the formal variable. This is impossible because the ordinary derivative $A'$ would have residue $-X\ne0$ at zero. This proves (269).

### The auxiliary polynomial

Write $v(m)=\dim_k V_m$. The boxes defining these spaces give
$$
                    v(3N)\le 3^d v(N).
$$
Indeed cover $[0,9N^2]$ by nine translates of $[0,N^2]$ and each of the other $2h+1$ intervals by three translates. A shift just multiplies the entire space by a monomial of the defining type. By summing the increments with step $B$ over $2N\le M\le3N$, some $M$ in this interval satisfies
$$
                  v(M)-v(M-B)\le \frac{B\,3^d}{N}v(N).
$$
Choose
$$
                          Z=\sum_{i=0}^N F_i(x)\ell(x)^i,\qquad F_i\in V_N .
$$
These give $(N+1)v(N)$ independent parameters, by using (269) for a monomial basis over $k(X)$ extracted from the defining list of $V_N$, of size at most $(N+1)^d$. In particular a nonzero choice gives a nonzero polynomial.

For $0\le j<JN$ take the constant coefficient in the formal logarithm variable of $\delta^j Z$, using $\delta\ell=x-X$. It belongs to $V_M$. In fact each differentiation adds at most one to the ordinary polynomial degree beyond the monomial factors, and a factor $X$ can be added only on lowering the logarithm power. Thus the two bounds needed are $N^2+JN\le M^2$ and $2N\le M$. Require this coefficient to lie in $B_1 V_{M-B}$, a subspace of $V_M$. Multiplication is injective. The total number of constraints is at most
$$
              JN\big(v(M)-v(M-B)\big)\le JB\,3^d v(N)<(N+1)v(N).
$$
For a resulting nonzero $Z$, every common zero of $B_1,\ell$ off $0,1$ has multiplicity at least $JN$, since $JN<p$ and the derivative multiplier is nonzero there. But
$$
           \deg Z\le N^2+(2h+2)Np\le dNp .
$$
This gives at most $dp/J<p/(8C)$ such roots. Every pole of $D$ is among them, proving the required small support bound and hence the theorem.

## A finite version using harmonic sums

Here is a practical necessary test for the same conclusion. After subtracting a multiple of $L$, write the new vector as a sum of columns $a^s-1$ with $2\le a\le g$. Put
$$
             P(x)=\ell(x)J_1(x),\qquad P_j=[x^j]P=\frac1{2j}-H_j,
               \quad H_j=\sum_{u=1}^j1/u\quad (1\le j\le p-1).
$$
The equality follows by division by $x-1$, with $P_0=0$. With $r_a$ the reciprocal of $a$ modulo $p$, define
$$
        W_a(x)=\sum_{j=1}^{p-1}(P_j-P_{[r_a j]})x^j,\qquad
        m_a=P_{r_a}-P_1,\qquad U_a=(W_a+m_a\ell)/x .
$$
Brackets here use representatives $1,\ldots,p-1$. If the adjusted vector is $\sum c_a(a^s-1)$, then
$$
           \ell(x) D(x)/x=\sum c_a U_a(x),\qquad
                    \sum c_a (U_a(x)+U_a(1-x))=0 .                           \tag{272}
$$
Indeed $P(x^a)$ mod $x^p-1$ has the permuted coefficients, and agrees with $\ell(x)J_a(x)$ modulo $(x-1)^{p-1}$ since $\ell(x^a)\equiv a\ell(x)\bmod (x-1)^p$ by the truncated logarithm at one. Thus (266) identifies $\ell D$ with $\sum c_a W_a+\lambda\ell/2$ modulo $(x-1)^{p-1}$. Both sides have degree at most $p-1$ and constant term zero, so they coincide. The coefficient of $x$ vanishes on the left, which determines $\lambda/2=\sum c_a m_a$. This proves the first formula. The second follows by the symmetry of $\ell$ and (266).

Compute the low coefficients of $U_a(x)$ directly. For $U_a(1-x)$ through degree $p-2$ use
$$
      \frac1{1-x}\left(m_a\ell(x)+
           \sum_{s=2,4,\ldots,p-3}(a^s-1)\frac{B_s}{s!}\ell(x)^s\right)
                              \pmod {x^{p-1}}
$$
by setting $t=\log(1-x)$ in the calculation of (266). The column at six is the sum of those at two and three for $p\ge13$, by the control $G$.

Run `python sparse_units.py 10000` with python-flint and assertions enabled. For every prime $17\le p<10000$, the [program](sparse_units.py) gives the conclusion of the theorem whenever the indices in (264) are contained in
$$
                         \{1,2,3,6\}\cup\{u,v\}
$$
for **any** two additional indices. It projects all columns modulo those at two and three, checking that these two pivots are independent, the column at six becomes zero and all the other projected columns are nonzero and pairwise projectively distinct. Thus only the known relation can remain, even over the algebraic closure. It uses coefficients through degree ten with a fallback through degree 32 or $p-2$, whichever is smaller. The separate check on pairs before projection works for $13\le p<10000$. In either test the conclusion on the unit vector determines the measure too, by (272) and the distinct simple fractions of $D$. At $11,13$ the conclusion already holds for every input by the single nonstandard orbit, with the unit vector then determined since these primes are regular. Indeed the nonstandard part has degree six and the equal-coordinate points are absent by evaluating $\ell(-1)$.

The run counts 2,866,352 columns including the small primes. For the 2,042 columns at primes through 199 it also checks the coefficient formulas by polynomial substitution and division after clearing the two factors at one.

[SparseUnits.lean](SparseUnits.lean) checks the permutation identities, pole cancellation, control and projective calculations, Wronskian order arithmetic, dimension and zero count inequalities, and the final degree and residue bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SparseUnits.lean` from `notes/uniform-fermat/lean`. The Wronskian and independence arguments, the auxiliary construction and the column computations are outside Lean.
