# The global index of the Fermat line order

Fix a prime $p\ge11$ and put $n=p-1$, $e=\mathbf1_{3\mid n}$, $b=1+e$, $Q=X^2-X+1$. The nonstandard points on $x+y=1$, $x^p+y^p=1$ are the roots of the squarefree monic polynomial
$$
 R=\frac{X^p+(1-X)^p-1}{pX(X-1)Q^b}.
$$
Let $\mathcal O$ be the product of the integer rings of the fields in $\mathbb Q[X]/R$ and put $I=[\mathcal O:\mathbb Z[X]/R]$. A large index is necessary for a rational factorization. If $p\ge512$ and $R=gh$ is a nontrivial monic integral factorization with $d=\min(\deg g,\deg h)$, then
$$
                  pd\le 24\log I.                                      \tag{1}
$$
Indeed the smaller invariant factor has degree $d/6$ by Helou's factor correspondence. The line resultant is the sixth power of the invariant resultant, and divides $I$ by the inclusion in the product of the two polynomial orders. Apply the [archimedean resultant estimate](factor-resultant.md). The index here is for the full line polynomial of degree $n-2-2b$.

This note gives a finite computation of $I$ without rational factorization of $R$, and a conditional estimate $\log I=O(p^2/\log\log p)$ from the supplied explicit height inequality just at cyclotomic arguments. The finite certificates and the polynomial discriminant estimate below are unconditional deductions in this proof draft. The local calculations and global analytic arguments await independent review.

## One Smith matrix away from the order primes

Put $H=(T^n-1)/((T+1)\Phi_3(T)^e)$. In $\mathbb Z[T]/H$ define
$$
 B=\frac{\operatorname{rem}((1+T)^n-1,H)}p.
$$
This has integral coefficients. Modulo $p$, the roots of $H$ are distinct elements of $\mathbb F_p$ different from $-1$, and the numerator vanishes at each one. Let $s_i$ be the positive Smith entries of multiplication by $B$ in the power basis. All are nonzero since $|\zeta|=|1+\zeta|=1$ requires $\zeta$ to be a primitive cube root. For every $q\nmid6n$, including $q=p$, one has
$$
\begin{aligned}
 v_q(|\operatorname{disc}R|)&=\sum_i v_q(s_i),\\
 v_q(|\operatorname{Disc}\mathcal O|)&=\sum_i (v_q(s_i)\bmod2),\\
 v_q(I)&=\sum_i\lfloor v_q(s_i)/2\rfloor .
\end{aligned}                                                         \tag{2}
$$
Indeed $\mathbb Z_q[T]/H$ is a product of unramified integer rings. On a component of degree $f$ the map is $q^a$ times an automorphism, with $a=v_q((1+\zeta)^n-1)-\mathbf1_{q=p}$. It contributes $f$ copies of $a$. The [local quadratic calculation](critical-index.md#a-local-formula-including-the-exponent-prime) gives the three contributions per geometric center. Geometric roots with $a=0$ contribute zero. The remaining $q\mid6n$ are given by the [order-prime Newton polygons](order-primes.md).

For larger $p$ one can find **every** prime away from $6n$ contributing to $I$ without constructing this matrix. For $m\mid n$, let $\rho$ be a primitive $m$th root, and for $0\le i,j<m$ with $\gcd(i,j,m)=1$ form $\alpha=1+\rho^i-\rho^j$. Omit exact zeros. Let $c$ be the least positive integer such that $c/\alpha\in\mathbb Z[\rho]$. This is the common reduced denominator of the inverse of $1+T^i-T^j$ modulo $\Phi_m$. The adjugate shows $c\mid |N(\alpha)|\le3^{\varphi(m)}$.

For $q\nmid6n$, $v_q(c)$ is the maximum of $v_{\mathfrak q}(\alpha)$ over places above $q$, since $q$ is unramified. At most one $\eta\in\mu_n$ can satisfy $1+\zeta\equiv\eta\pmod{\mathfrak q}$, because reduction is injective on $\mu_n$. If there is a match at finite positive depth, $v_{\mathfrak q}((1+\zeta)^n-1)=v_{\mathfrak q}(1+\zeta-\eta)$. At an exact zero all other choices of $\eta$ give units. Every pair occurs with $m$ the order of the subgroup it generates. Thus $q\mid I$ exactly when one of the denominators is divisible by $q^{2+\mathbf1_{q=p}}$. For each such prime the local formula supplies the exponent. One may identify conjugates, interchange the two positive terms and, when $m$ is even, permute the three signed roots and divide by the new first term. These operations preserve the denominator. The calculation retains representatives with the given generated order.

The [certificate](index_certificate.py) checks complete indices at the 75 prime exponents from 11 through 401. Exactly 38 of these orders are maximal. The ten exponents with index away from $6n$ have the following triples $(p,q,v_q(I))$.

| $p$ | 61 | 157 | 181 | 233 | 241 | 313 | 347 | 349 | 367 | 379 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $q$ | 11 | 79 | 11 | 59 | 11 | 79 | 1039 | 59 | 13 | 757 |
| $v_q(I)$ | 6 | 6 | 6 | 12 | 6 | 6 | 6 | 12 | 6 | 6 |

Two larger certificates give $I_{1009}=2^{924}\cdot3^{24}\cdot7^{90}\cdot17^6\cdot71^6\cdot337^6$ and $I_{1051}=2^{36}\cdot5^6\cdot7^6\cdot701^6$. At 1009 the invariant $T_p$ is coprime modulo 101 to $X^{101^j}-X$ for $j=1,2,3$. Hence any smaller factor upstairs has degree at least 24. At 1051 the sixfold correspondence already gives degree at least 6. In both cases $24\log I<pd$ at that lower degree, a strict comparison certified with integers using $\log2<7/10$. Thus the line polynomials of degrees 1002 and 1044 respectively are irreducible. An independent modular degree check uses just 11 and 101 at the first exponent and 59 at the second. On the whole curves this establishes upper bounds for the minima.

## The same calculation on an off-line section

There is a version that uses just the equation of a monogenic section. Let $f\in\mathbb Z[X]$ be monic and squarefree over $\mathbb Q$. In $\mathbb Z[X]/f$ take the Smith entries $u_i$ of multiplication by $f'$. This is a single integer matrix for every finite prime. At any odd $q$ for which $\gcd(\bar f,\bar f',\bar f'')=1$, the three equalities in (2) hold for $f$, with $u_i$ in place of $s_i$ and the normalization of $\mathbb Z[X]/f$ in place of $\mathcal O$.

Indeed its cokernel is $\mathbb Z[X]/(f,f')$. Over an unramified splitting ring at $q$, simple roots of $\bar f$ give zero cokernel. Each common root of $\bar f,\bar f'$ is exactly double, and $f'$ has a unique lift $c$ of its zero in that disk since $f''(c)$ is a unit. Locally the completed cokernel is the unramified integer ring modulo $f(c)$, by using $f'$ as a parameter. Meanwhile $f(c+T)=f(c)+T^2 v(T)$ with $v(0)$ a unit. Since two is invertible, extracting the power-series square root of $v(T)/v(0)$ changes the parameter to give $f(c)+v(0)Z^2$. At depth $a=v_q(f(c))$ the order has discriminant exponent $a$, and its quadratic algebra has maximal-order discriminant exponent $a\bmod 2$ by the tame quadratic classification. Each residue conjugate contributes once to both counts. The hypothesis only involves the common zeros and allows other critical points to coalesce elsewhere. The candidate exceptions consist of two and the primes in the support of the finite abelian group $\mathbb Z[X]/(f,f',f'')$, by reduction modulo $q$. This group is given by the two multiplication matrices for $f'$ and $f''$ on the same power basis.

For example, on $F_{11}$ take $y=x^2+bx+c$ and $f=x^{11}+(x^2+bx+c)^{11}-1$. At seven the positive Smith valuations are $(1,1)$ for $(b,c)=(3,5)$, $(2,2)$ for $(31,40)$, and $(3,3)$ for $(80,285)$. The three field-discriminant exponents are $2,0,2$. On $y=x^2$ at five there are eleven entries of valuation one and field-discriminant exponent eleven. The integer matrix computation in the certificate agrees with the [independent local-field calculations](../conic-exclusion/finite-threshold.md#the-local-ring-of-the-point-itself). These examples illustrate the arithmetic information lost by using only the polynomial discriminant. To apply such a test uniformly on the whole curve one still needs control of the exceptional primes, denominators in the choice of affine chart, and the heights of the varying equations.

### A bounded-degree test for the exceptional primes of a moving graph

Take any monic $G\in\mathbb Z[X]$ of degree $e\ge2$ and any prime $p\ge11$ for which $f=X^p+G^p-1$ is squarefree over $\mathbb Q$. Put $n=p-1$ and define
$$
 U=X^n+G^nG',\qquad
 J=nG'(XG'-G)+XGG'' .
$$
The polynomial $J$ has degree $2e-1$ and leading coefficient $pe(e-1)$. One can compute a nonzero integer $N$ such that **every odd prime outside $pN$ admits the exact Smith discriminant and index formulas above**, with
$$
             \log|N|=O_e\big(p(\log p+\log(2H))\big),\qquad
             H=\max_j |[X^j]G| .
$$
The test puts all candidate exceptional primes in an integer of controlled size for every graph of the stated degree, including graphs whose coefficients vary with $p$.

Indeed $f'=pU$ and direct differentiation gives the [Lean identity](LineIndex.lean)
$$
                XG U'-nG U=G^n J.
$$
If $f,f',f''$ vanish at a common residue in characteristic $q\ne p$, then $U=U'=0$ there. Also $G\ne0$ there, since $G=0$ and $f=0$ force $X^p=1$ and $U=X^n\ne0$. Hence every such residue is a common zero of $f,U,J$. Choose $t\in\{0,\ldots,2e-1\}$ with $N=\operatorname{Res}(J,f+tU)\ne0$. There are at most $2e-1$ forbidden values since $f,U$ have no common complex zero and each root of $J$ forbids at most one $t$. The common residue makes $q\mid N$ even if reduction lowers a degree. Finally $\|J\|_1\ll_e pH^2$, $\|f+tU\|_1\ll_e((e+1)H)^p$, and $\deg(f+tU)=ep$. Hadamard's bound for the Sylvester matrix gives the claimed logarithmic estimate.

In fact the total error in the field discriminant is small even at the exceptional primes. For an integer $u>0$ put $\operatorname{sf}(u)=\prod_{v_q(u)\text{ odd}}q$. For the Smith entries $u_i$ of multiplication by $f'$ and the product $\mathcal O_f$ of the integer rings of all the fields in $\mathbb Q[X]/f$, the following estimate is unconditional:
$$
 \left|\log|\operatorname{Disc}\mathcal O_f|-
                \sum_i\log\operatorname{sf}(u_i)\right|
        \ll_e p\log(2pH).                                                 \tag{G}
$$
More explicitly, put $D=ep$ and $S=\{q\text{ prime}:q\le2e+1\}\cup\{p\}$. The left side is at most
$$
     (4e-2)\log|N|+D\sum_{q\in S}(\log q+\log D).
$$

To see this, take $q\notin S$ and pass to an unramified extension splitting the residues. The leading coefficient of $J$ is a unit at $q$. At a nonordinary root $z$, let $m$ be its multiplicity in $\bar f$, $l$ its multiplicity in $\bar U$, and $j$ its multiplicity in $\bar J$. Since $G(z)\ne0$, the differential identity gives $j\ge l-1$, including in positive characteristic. Also $l\ge m-1$ since $f'=pU$. Thus $m\le j+2\le2e+1<q$ at every such root. Every local field factor above it has ramification index at most $m$, hence is tame. Their total field-discriminant exponent in this geometric disk is at most $m-1\le j+1$. The number of positive elementary-divisor exponents from the disk is its cokernel dimension after reduction, $\min(m,l)\le j+1$. The number of odd ones is bounded by the same number. Both nonnegative counts therefore differ by at most $j+1$. Summing over all nonordinary residue roots gives at most $2\deg J=4e-2$, since each $j\ge1$ and the sum of the $j$ is at most $\deg J$. Ordinary disks agree exactly even at a prime having nonordinary disks elsewhere. Unramified base change preserves the rational-prime valuation of a discriminant, as well as the elementary divisors with multiplicity. Only primes dividing $N$ make an error in this range.

At each $q\in S$ the odd-entry count is at most $D$, and the maximal-order discriminant exponent is at most $D(1+\log_q D)$. For the latter, a local field with ramification index $r$ has different exponent at most $r-1+r v_q(r)$ over its maximal unramified subfield. Indeed in the derivative of the Eisenstein polynomial of a uniformizer the terms have distinct valuations modulo $r$, and the leading term has the stated valuation. Weight this by residue degree and sum. This proves the explicit inequality and (G). [Local different bound, §6](https://websites.math.leidenuniv.nl/algebra/localfields.pdf)

The discrepancy really occurs. For $p=11$, $G=X^2+80X+13$ and $q=13$, the positive Smith valuations are $(2,2)$, so their odd count is zero. The maximal-order discriminant has exponent two. The only repeated residue root is $6$ of multiplicity three. The first four coefficients of $f(6+T)$ modulo $13^3$ are $1352,1183,936,1659$, giving a single slope $-2/3$ and a tame cubic. The certificate compares the two discriminants directly. The estimate (G) reduces the global field-discriminant question for these graphs to a lower bound on the explicitly computable sum of log squarefree parts. The [quadratic-graph argument](../conic-exclusion/quadratic-graphs.md) proves the requisite uniform lower bound in degree two under the supplied height inequality, including rational coefficients with unbounded denominators. General plane auxiliary curves require additional arguments.

The graph $y=x^2$ gives a necessary check on any proposed lower bound. Here $f=X^{2p}+X^p-1$ satisfies $|\operatorname{disc} f|=5^p p^{2p}$. Indeed $f'=pX^{p-1}(2X^p+1)$ and $X^p$ takes the two roots of $T^2+T-1$, each $p$ times. The corresponding values of $2T+1$ have product $-5$. Thus the log field discriminant is only $O(p\log p)$ on this graph. Its defining relation $Y-X^2$ has Mahler measure zero. The proposed lower bound for positive-Mahler-measure curves in the [whole-curve draft](dominant-factor.md#consequence-for-the-whole-fermat-curve) distinguishes this family.

## Size of the polynomial discriminant

Let $W_n^*$ be the absolute product of the nonzero $1+\zeta-\eta$ over ordered pairs of $n$th roots of unity. Then
$$
 |\operatorname{disc}R|=
 \begin{cases}
 W_n^*/(3p^{n-1}) &3\nmid n,\\
 324W_n^*/(n^8p^{n-3}) &3\mid n.
 \end{cases}                                                         \tag{3}
$$
For the first case compare [Helou's discriminant formula](https://doi.org/10.1090/S0025-5718-97-00870-3). For both, let $P=X(X-1)Q^bR$ and $L(T)=(1+T)^{\deg R}R(T/(1+T))$. The critical points of $P$ have the form $\zeta/(1+\zeta)$ with $\zeta\ne-1$. The [derivative identities](factor-resultant.md#how-much-of-a-resultant-can-come-from-small-primes) give
$$
 |\operatorname{Res}(R,P')|=|\operatorname{disc}R| T_p(0)^{2b}
 =\prod_{\zeta\ne-1}|L(\zeta)|,
 \qquad p\zeta\Phi_3(\zeta)^b L(\zeta)=(1+\zeta)^n-1
$$
in the last identity at ordinary centers. The product of $|\Phi_3(\zeta)|$ there is $3$ when $3\nmid n$ and $n^2/3$ when $3\mid n$. Evaluate $T^n-1$ at the cubic roots in the first case and its derivative there in the second, removing their mutual distance $\sqrt3$. At each of the two exact centers the regularized product over $\eta$ has modulus $n$ and $|L(\zeta)|=n/6$. Finally $T_p(0)$ is $1$ or $n/6$ respectively. Multiplication gives (3).

Set $A=m(1+X+Y)=\int_0^1\log^+|2\cos(\pi t)|\,dt$ by Jensen's formula. For every even $n\ge2$,
$$
           |\log W_n^*-An^2-2e\log n|<40 .                             \tag{4}
$$
For $\zeta=\exp(2\pi i k/n)$ the number $(1+\zeta)^n=(-1)^k(2\cos(\pi k/n))^n$ is real. Write $g(t)=\log^+|2\cos(\pi t)|$, with $g(1/2)=0$. Away from the exact centers and $\zeta=-1$ the log product over $\eta$ differs from $ng(k/n)$ by $\log|1\pm r|$, where $r=\exp(-n|\log|2\cos(\pi k/n)||)$. Concavity of $\log(2\cos(\pi t))$ on $[0,1/2)$, using its chord on $[0,1/3]$ and its tangent at $1/3$ to the right, gives
$$
 |\log|2\cos(\pi t)||\ge 3\log2\ \operatorname{dist}(t,\{1/3,2/3\})
$$
by symmetry. At the noncentral grid points the scaled distance is at least $1/3$. Each shell $[j+1/3,j+4/3)$ contains at most eight scaled distances, so $\sum |\log|1\pm r||\le16\sum_{j\ge0}2^{-1-3j}<10$. At $\zeta=-1$ the contribution is zero. Each exact center contributes $\log n$. Finally the variation of the piecewise derivative $g'$ is $4\pi\sqrt3$. On each grid cell the integral error of linear interpolation is bounded by $n^{-2}$ times the variation of $g'$ on that cell, counting jumps once or assigning the internal jumps to the adjacent one-sided interval. Thus $|n\sum g(k/n)-n^2\int g|\le4\pi\sqrt3$. These errors give (4).

## What the supplied height inequality buys

In $K=\mathbb Q(\mu_n)$, put $w=(1+\zeta)^n$ and let
$$
 E_n=\sum_{\zeta:\ w\ne0,1}\sum_{v\text{ finite}}
           (\operatorname{ord}_v(w-1)-1)_+\,\frac{\log Nv}{[K:\mathbb Q]} .
$$
Here $\operatorname{ord}_v$ has value one at a local uniformizer. Equation (2) bounds the good-prime log index by the corresponding part of $E_n$, since $\lfloor a/2\rfloor\le(\operatorname{ord}_v(w-1)-1)_+$. Summing over $\zeta$ gives a Galois-invariant total at any place above $q$, and $\sum_{v\mid q}\log Nv/[K:\mathbb Q]=\log q$ for these unramified primes. At $q\mid6n$, twice the local log index is bounded by the local log of $W_n^*$ by (3). For each ordinary $w-1$ the first power at each such place costs at most $\log(6n)$ in total, also allowing ramification. The two regularized values cost at most $2\log n$. Therefore
$$
                 \log I\le E_n+\tfrac n2\log(6n)+\log n.                \tag{5}
$$

Use the [supplied slope-one inequality](../../uniform-fermat/lean/UniformFermat/Input.lean) just at these $w$. Write its coefficients as $1+1/(t+1), B_t,C_t,E_t$. The primes of $w$ cost at most $\log2$ in normalized radical since $1+\zeta$ is integral of norm at most $2^{[K:\mathbb Q]}$. The primes of $w-1$, with multiplicity, cost at most $h(w-1)\le h(w)+\log2$, and $h(w)\le n\log2$. The normalized log field discriminant is at most $\log n$ by the cyclotomic discriminant formula. Subtracting the radical for $w-1$ from the sum with multiplicity gives
$$
 E_n\le \frac{n^2\log2}{t+2}
    +n\big[B_t\log n+C_t(1+\log n)^{E_t}+2\log2\big].                 \tag{6}
$$
For fixed coefficient families with each $t$ allowed, taking $n\to\infty$ and then $t\to\infty$ gives $\log I=o(p^2)$. With the explicit coefficients in the input, take $t=\lfloor\log\log n/2^{18}\rfloor$ for large $n$. Then $B_t=E_t=O((\log n)^{1/32})$ and $\log C_t=O((\log n)^{1/4})$. The bracket is $n^{o(1)}$. Consequently
$$
 \log I=O(p^2/\log\log p),\qquad
 \log|\operatorname{Disc}\mathcal O|=Ap^2+O(p^2/\log\log p).           \tag{7}
$$
The second assertion uses (3), (4) and $|\operatorname{disc}R|=I^2|\operatorname{Disc}\mathcal O|$.

A single factor now accounts for all but $O(p/\log\log p)$ degrees. Indeed set $M=24\log I/p$ and $D=\deg R$. Every union of factors of degree at most $D/2$ has degree at most $M$ by (1). For $D>4M$, if all factors had degree at most $D/2$, all would have degree at most $M$. Accumulating them until their sum first exceeds $M$ would then give a sum in $(M,2M]$, a contradiction. The unique largest factor consequently has complement of degree at most $M$.

Even at this stage, its field $L$ satisfies $\log |\operatorname{Disc}L|=Ap^2+O(p^2/\log\log p)$. To see this, the complement has degree $s=O(p/\log\log p)$ and logarithmic Mahler measure at most $m(R)=O(p)$ by the coefficient bound for $P$ and the unit-circle factors removed from $P$. For an integral monic factor of degree $k$, the Vandermonde determinant gives $\log|\operatorname{disc}f|\le2\log(k!)+2(k-1)m(f)$. Summing over complementary factors bounds their total log field discriminant by $O(s\log p+sp)$. Subtract from (7).

To conclude eventual irreducibility, apply a single fixed evaluation of the same supplied hypothesis at $u=x^p$ for an irreducible-factor root. The coordinates $x,1-x$ are integral units since $R(0)=R(1)=1$ and their monic factors divide $R$. Both $u$ and $1-u$ are units. With $d=[\mathbb Q(x):\mathbb Q]$, the [Lean theorem](LineIndex.lean) gives directly
$$
       (p-2B(d-1))h(x)\le 2B\log d+C(1+\log d)^E.                      \tag{8}
$$
The sixfold orbit height bound $h(x)>\log(6/5)$ was proved in the [resultant argument](factor-resultant.md#from-the-derivative-to-the-resultant). A complementary factor would have $d=o(p)$ while (8) would have a left side $\gg p$ and a right side $o(p)$. This contradiction gives the eventual line theorem. Applying the separate [whole-curve proof draft](dominant-factor.md#consequence-for-the-whole-fermat-curve) then identifies $L$ with the unique residue field up to isomorphism of a minimum-degree non-torsion point for sufficiently large $p$. It gives $\log\operatorname{rd}(L)=Ap+O(p/\log\log p)$ for those fields. The exact minimum for all primes remains open.

## Two fixed height inequalities suffice for the eventual line theorem

Here is a narrower proof target for independent verification. Use the supplied slope-two instance $t=4$ just for the unit powers, and the slope-one instance $t=7$ just for $w=(1+\zeta)^n$ in cyclotomic fields. Their radical slopes are $11/5$ and $9/8$, respectively. The coefficient of the log root discriminant at the second instance can be any fixed finite constant.

At $B=11/5$, take $\delta=1/100$ in [the uniform unit degree theorem](LineUnitDegree.lean). Each irreducible residual factor has degree at least $1+9p/40$ for large $p$. A nontrivial cut of smaller degree $d$ contains at least one such factor. The [archimedean cut estimate (3)](critical-index.md#no-single-prime-can-account-for-a-rational-split) then forces
$$
  \frac{\log I}{p^2}\ \ge\ \frac{9A}{80}-o(1),
  \qquad A=m(1+X-Y)>0.
$$
For the upper bound keep the sum of heights in (6) before applying $h(w)\le n\log2$ term by term. At slope $9/8$ the excess at repeated primes of $w-1$ is bounded by $h(w)/9$ plus $O(1+B_7\log n+C_7(1+\log n)^{E_7})$. Indeed the radical of $w-1$ is bounded below by $(8/9)h(w)$ less these errors, and its finite valuation sum counted with multiplicity is at most $h(w)+\log2$. Summing gives
$$
  \sum_{\zeta^n=1,\ w\ne0,1}h(w)
    =n\sum_{\zeta^n=1}\log^+|1+\zeta|=n^2 A+o(n^2).
$$
Here set $\log^+(0)=0$. Conjugation permutes the roots of unity, the summands are continuous on the circle, and Jensen gives their mean $A$. At the omitted zero and exact contacts the heights vanish. The exceptional-prime correction in (5) is $o(p^2)$. Consequently $\limsup\log I/p^2\le A/9$. The two bounds differ by $A/720>0$. This proof draft needs only these two fixed instances, with no dependence on how their constants vary with the slope. Independent proof of the cut estimate and the critical-index mass bound remains the principal step in formalizing this implication.

## Reproduction and scope of the checks

With python-flint installed, run `python index_certificate.py --bound 401 --extra 1009 1051 --gp gp` from this directory. The script cross-checks the Smith index and both exact Wendt identities through exponent 61, and compares against independent PARI maximal-order field discriminants through 43. At $(p,q)=(61,11),(157,79)$ it also compares the positive local indices against PARI maximal orders at $q$.

From `notes/uniform-fermat/lean`, run `lake build UniformFermat.Input` and `lake env lean ../../fermat-minimum-degree/mirimanoff/LineIndex.lean`. Lean proves the field discriminant bound for an integral generator by the actual power-basis determinant, the vanishing of the supplied radical at the unit power, (8), the graph curvature identity and its multiplicity bound in arbitrary characteristic, and the abstract Gauss-lemma step turning (1) and a strict index comparison into rational irreducibility. The uniform graph estimate (G), equations (1)–(7), and the passage from the distinguished line to the whole curve are manuscript proofs.

The [unit degree formalization](LineUnitDegree.lean) combines two previously separate inputs to (8) and proves a uniform linear lower bound for the degrees of nonstandard integral generators on the Fermat line. From the same pinned environment build its two local imports and run it with

```sh
src=../../fermat-minimum-degree/mirimanoff
lake build UniformFermat.Input Mathlib.Data.Nat.Choose.Dvd
lake env lean -R "$src" -o .lake/build/lib/lean/LineIndex.olean "$src/LineIndex.lean"
lake env lean -R "$src" -o .lake/build/lib/lean/UnitHeightGap.olean "$src/UnitHeightGap.lean"
lake env lean -R "$src" "$src/LineUnitDegree.lean"
```

The endpoint `line_quarter_of_relative_abc` uses the proposition copied from the supplied statement file. For each $c<1/4$, every number field containing a nonstandard solution on the Fermat line has degree at least $cp+1$ for all sufficiently large prime exponents. The proof derives both integral units from the equation and works in the field generated by one coordinate. The theorem requires no factorization or height bound as an additional hypothesis. The largest-factor estimate still requires the manuscript argument.
