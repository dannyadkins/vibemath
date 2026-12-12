# Vanishing moments at a totally ramified slope

**Research draft.** This gives uniform restrictions at the last single-cusp configuration of the [pencil problem](pencil.md#the-totally-ramified-orbit). The trace digit contains more information than its highest coefficient. It leads to an extra vanishing moment even with just the three original logarithm equations, and to a parity restriction with the higher equations. The arithmetic and analytic inputs require independent review.

Use a prime $p\ge11$, $P=p-1$, and the unit slope $\mu=x/(y-1)$ in that calculation. Suppose the slope is nonrational over $\mathbb Q_p$ and write $m\in\mathbb F_p\setminus\{0,-1\}$ for its residue. Put $\mu_0=\operatorname{Tr}(\mu)/P$, with $\nu(p)=P$, and use
$$
 \nu(\mu-\mu_0)=nP+k,\qquad 1\le k<P,\qquad d=P-k.
$$
Here nonrational means $\mu\notin\mathbb Q_p$. The local polynomial $x^p+y^p=1$ is in the chart with $y$ near one. Use the logarithm digit from the comparison with the local rational line of slope $\mu_0$, a divisor class calculation as in [(112)](pencil.md#unit-slope).

For integers $i$ put
$$
                     T_i=\sum_{a=1}^d\binom da m^a a^{d-i}.                  \tag{134}
$$
Suppose [(21)](poles.md#a-binomial-identity) holds at every parameter for the digit. Then

* $k\ne1$, and $n=0,\ k=2$ is impossible.
* $T_{-1}=T_0=T_1=T_2=0$. In particular the polynomial $D^{d-2}(1+M)^d$ with $D=M\partial_M$ has a root of multiplicity at least **four** at $M=m$.
* Let $N$ be the least $i\ge2$ with $T_i\ne0$. Put $L=\lfloor N/k\rfloor$ if $n=0$, and $L=0$ otherwise. Then
$$
                   T_i=0\quad(-1-L\le i<N),\qquad 2N+L<d.                    \tag{135}
$$

Assume also the [higher homogeneous relations](homogeneous.md) in the [longer range](cusp-jets.md#longer-homogeneous-relations), available in particular at regular primes $p\ge17$ in the proof draft. Then **$N$ is even**. Thus $T_3=0$ as well, giving multiplicity at least **five** for $D^{d-3}(1+M)^d$. This includes the case $k=2,\ n>0$ where the degree of the direct fifth equation would be too large for the usual root count. We give additional necessary linear equations below. These results do not prove the absence of every such slope.

## The complete trace digit

The moment $T_{-1}$ vanishes by (113), and so do $T_0,T_1$. Thus, writing $x=-m$ temporarily and $L_i(x)=\sum_{a=1}^P x^a/a^i$, if $k=1$ then
$$
                     T_{-1}=L_{-1}(x)+L_0(x)=x/(1-x)\ne0 ,
$$
since $\binom{P-1}a=(-1)^a(a+1)$ modulo $p$, also at $a=P$ using zero above the top. Here $L_0(X)=(X-X^p)/(1-X)$ and $L_{-1}=D L_0$. This eliminates $k=1$. Also $T_{d-1}=d m(1+m)^{d-1}\ne0$, so $d\ge3$ and $N$ exists.

Write $v$ for the uniformizer $\rho$ of (111) when used as a series variable. Reduce the expansion of $(\mu-\mu_0)/p^n$ in the uniformizer basis coefficientwise modulo $p$, obtaining $\Delta(v)$ of order $k$. Put
$$
 h(v)=\begin{cases}
 \log(1+\Delta(v)/m),& n=0,\\
 \Delta(v)/m,& n>0,
 \end{cases}
 \qquad
 G_a(v)=\begin{cases}
 (\exp(a h(v))-1)/a,& n=0,\\
 h(v),& n>0 .
 \end{cases}
$$
Use truncated series through degree $P$, with $k\ge2$. Up to a common nonzero factor the digit is
$$
            z_a(b)=m^a[v^P](e^v-1)^a e^{bv} G_a(v),\qquad 1\le a\le d,        \tag{136}
$$
and it vanishes for $a>d$.

Indeed the trace takes $P$ times the constant coordinate in the uniformizer basis since $\rho^P/p$ is a rational unit. After removing $p^n$, only terms at order exactly $P$ contribute to the digit. More explicitly one works with series in $\rho$ having integral coefficients in $\mathbb Z_p$, positive order and coefficients read modulo $p$. The power $\rho^P$ contributes a common unit after dividing by $p$. All smaller positive powers have zero trace and all higher orders have trace divisible by $p^2$.

In the integral in $T=\mu-\mu_0$, a term of degree $i\ge p$ after integration has order at least $i(nP+k)-P v_p(i)>nP+P$ by $P v_p(i)\le i-1$. For $i<p$ use the series $w=\rho W$ of (111). The positive coefficients through degree $p-1$ of $W$ in $T$ vanish modulo $p$, and the same holds for its derivative through degree $p-2$. At this precision one may therefore hold $w=w_0$ fixed in the integrand
$$
                   w_0^a (1+w_0)^{b-p}(\mu_0+T)^{a-1}\,dT .
$$
When $n>0$ only its constant coefficient in $T$ contributes. When $n=0$ integrate the full power. The resulting slope factor after removing $p^n$ is exactly $m^a G_a(v)$.

Finally after substituting $w_0=vW_0$, the reduction of (111) gives
$$
 W_0^P=\sum_{j=1}^{p-1}(-1)^{j-1}w_0^{j-1}/j,\qquad W_0(0)=1.
$$
The scalar on the other side is fixed by the constant term. Since $W_0^p=1\bmod v^p$, this gives $v=\log(1+w_0)\bmod v^p$ and the asserted exponential formula. The factor $(1+w_0)^{-p}$ reduces to one through the degrees in use.

## Reading all the coefficients

Write $v(w)=\log(1+w)$, with $w$ now a formal variable. Use $A$ for an indeterminate. Define polynomials $c_j(A)$ by
$$
           \sum_{j=0}^{d-1}c_j(A)w^j
               \equiv w^{-k}v'(w)G_A(v(w))\pmod {w^d}.
$$
The exponential quotient in the definition of $G_A$ is expanded before specializing $A$. Substitution in a residue gives
$$
 z_a(b)=m^a\sum_{j=0}^{d-a}c_j(a)\binom b{d-a-j}.
$$
Indeed the coefficient in (136) has denominator $v^{P+1}=v^p$ in the residue. The factor $(w/v(w))^p$ can be replaced by one. All these changes of variable may first be performed in characteristic zero, truncating below degree $p$ before reduction.

Let $\mathfrak s(q,r)$ be the signed Stirling number of the first kind, the coefficient of $X^r$ in $(X)_{\underline q}$. Define
$$
 R_l(A)=\sum_{j=0}^l (d-A)_{\underline j}c_j(A)\,\mathfrak s(d-j,d-l)
                  \qquad(0\le l<d).
$$
In $U=1/u$ take
$$
   Q_i(U)=\sum_{a=1}^d a^{-i}\binom{aU}a z_a(a(U-1)).
$$
This is $U^i W_{-i}(1/U)$ on the allowed set. The entry with $a+[ra]\ge p$ is zero since the upper residue of the binomial is below $a$. Then
$$
 d!\,[U^{d-l}]Q_i=\sum_{b\ge0}[A^b]R_l(A)\,T_{i+l-b}.                        \tag{137}
$$
In fact $\binom{aU}a\binom{aU-a}{d-a-j}=\binom{d-j}a\binom{aU}{d-j}$. This gives (137) directly with no degree assumption on the polynomial $R_l$.

Write $\eta_l=\lfloor l/k\rfloor$ if $n=0$, zero otherwise. Then $\deg c_j\le\eta_j$ and $\deg R_l\le l+\eta_l$. If $n=0,\ l=kq$, the coefficient of $A^{l+q}$ in $R_l$ is
$$
                       (-1)^l ([v^k]h)^{q+1}/(q+1)!
$$
Only $j=l$ can contribute. The constant term for any $l$ is
$$
             r_l=R_l(0)=(d)_{\underline l}[v^{k+l}]h .                         \tag{138}
$$
Use $\mathfrak s(d-j,d-l)=(d-j)![w^{d-j}]v(w)^{d-l}/(d-l)!$ and the same residue substitution. In particular $r_0\ne0$.

## The interval of zeros

All three polynomials $Q_{-1},Q_0,Q_1$ vanish identically by the root argument of (113). In the nonlinear case $n=0$ take $l=kq$ in (137) with $i=-1$, successively for $1\le q\le L$. The greatest possible moment index is $kq-1<N$. The smallest is $-1-q$, with the nonzero coefficient calculated above. By induction $T_{-1-q}=0$. This proves the vanishing in (135).

Now $D^{d-N+1}(1+M)^d$ is a nonzero polynomial of degree $d$. It has a zero at zero, a zero of order at least $N-1$ at $-1$ and a zero of order at least $N+1+L$ at $m$. The last assertion follows by taking $D$ successively, since the values are the vanishing moments starting with $T_{N-1}$. Euler and ordinary derivatives through order $d$ give equivalent zero conditions at a nonzero point, by triangularity. If more than $d$ vanish, this is already impossible. Counting the zeros gives $2N+L<d$.

## Valuation two

Suppose $n=0,\ k=2$. Then $L\ge1$, so $T_{-2}=0$. For $x=-m$ use $\binom{P-2}a=(-1)^a(a+1)(a+2)/2$ through $a=P$ to get
$$
                 2T_i=L_i(x)+3L_{i+1}(x)+2L_{i+2}(x).
$$
At $i=-2$ the right side is $2x(2-x)/(1-x)^2$, by differentiating $L_0$ twice **before** evaluating. It follows that $x=2$. At $i=-1,0$ the vanishings now give $L_1(2)=1$ and $2L_2(2)=-3$.

But the finite dilogarithm satisfies
$$
       \frac12 L_1(X)^2=-X^p L_2(X)-(1-X^p)L_2(1-X).
$$
Indeed $L_1(1-X)=L_1(X)$ by the binomial expression $(1-X^p-(1-X)^p)/p$ reduced after integral division. Thus the derivatives agree. The difference has degree below $2p$, so is determined by its values at zero and one, both zero by the power sums. Also $L_2(-1)=0$ by pairing $a,p-a$. At two the identity gives $1+4L_2(2)=0$, contradicting $p>5$.

## Why the next moment must vanish

Suppose $N=2$. We may now assume $k\ge3$ or $n>0$, so $c_0,c_1,c_2$ in the $w$ coordinate are scalars. Divide them by $c_0$ and call the new list $1,c,e$. With this normalization
$$
\begin{aligned}
 R_1(A)&=-d(d-1)/2+(d-A)c,\\
 R_2(A)&=d(d-1)(d-2)(3d-1)/24-(d-A)(d-1)(d-2)c/2\\
 &\hspace{14mm}+(d-A)(d-1-A)e .
\end{aligned}
$$
Apply (137) with $(i,l)=(1,1),(0,2),(1,2)$ in that order. Since $T_2\ne0$, we get
$$
                    R_1(0)=R_2(0)=R'_2(0)=0 .
$$
Indeed the $T_3$ term of the last equation is killed by $R_2(0)=0$. The first two conditions force $c=(d-1)/2$ and $e=(3d^2-11d+10)/24$. Substitution gives $R'_2(0)=(d-2)(d+1)/24\ne0$. Thus $N\ge3$. This proves the fourfold zero assertion by applying $D$ at $m$.

## The parity argument and a further family of constraints

Now impose the hypotheses of (81) in the stated longer range. Use $p\ge17$ and let $J_{\max}=p-5-B$ with $B$ the prime-field root count of (118). It suffices here that $J_{\max}\ge N$, which follows for instance from the center inequality $p-3-B\ge2\lfloor(p+4)/3\rfloor-1$ in [the cusp calculation](cusp-jets.md#counting-enough-centers), using (135).

For $0\le i\le N$, (137) gives
$$
  \deg Q_i\le d+i-N,\qquad
  d!\,[U^{d+i-N}]Q_i=r_{N-i}T_N .                                           \tag{139}
$$
Indeed for $l\le N-i$ all contributing moment indices are between $-L$ and $N$. The upper endpoint occurs only at $l=N-i$ and the constant term of $R_l$. For $i>N$ the degree bound still holds, strictly.

Write $H^*_{ji}=U^{j-i} H_{ji}(1/U)$. For odd $3\le j\le J_{\max}$ the homogeneous equations give, at every permitted argument,
$$
             Q_j(U)=\sum_{2\le i<j,\ i\ {\rm even}} H^*_{ji}(U)Q_i(U).
$$
Every multiplier has degree at most $j-i-1$, because at least one factor $U(U-1)$ of homogeneous weight three occurs. Thus the whole right side has degree at most $d+j-N-1$. For $j\le N+k$ this is at most $p-2$, and the left side has degree at most $d\le p-3$. Both sides vanish at zero, so the equality is a polynomial identity. If $N$ were odd, $j=N$ would give $r_0 T_N=0$, impossible. This proves the evenness and hence the fivefold zero assertion.

More precisely for odd $j<N$ we get $r_{N-j}=0$ by the same comparison, including $j=1$ by $Q_1=0$. Also $r_N=0$ by $Q_0=0$. In the variable $v$ the coefficients of $h(v)/v^k$ vanish at **all odd offsets below $N$**, and at offset $N$.

There are further linear constraints. Put $\lambda=T_{N+1}/T_N$ and $h_{ji}=[U^{j-i-1}]H^*_{ji}$. For each odd
$1\le j\le \min(J_{\max},N+k)$ put $l=N+1-j$. Then
$$
     \lambda r_l+R'_l(0)=
            \sum_{\substack{2\le i\le N\\ i<j,\ i\ {\rm even}}} h_{ji} r_{N-i},
               \qquad r_l=R_l=0\quad(l<0).                                 \tag{140}
$$
This time compare the coefficient at $d+j-N-1$, using (137) on the left and (139) on the right. At $j=1$ the sum is empty. In particular all the equations with $j>N+1$ are homogeneous constraints on $r_0,r_2,\ldots,r_{N-2}$. The rank of these constraints at arbitrary primes remains open.

## Explicit linear coefficients

For $0\le l<d$ write $H_a=\sum_{b=1}^a1/b$. Then
$$
 R'_l(0)=-r_l(H_d-H_{d-l})+
       \sum_{b=0}^{l-1} r_b\frac{B_{l-b}}{l-b}
                 \left(\binom{d-b}{l-b}-1\right)+E_l ,                       \tag{141}
$$
where $B_1=-1/2$. The extra term is zero for $n>0$. For $n=0$ it is
$$
                   E_l=\frac12(d)_{\underline l}[v^{k+l}]h(v)^2.
$$
In particular for odd $k$ and even $l\le N$ it vanishes under the parity conclusion, since the offsets of the two factors of $h/v^k$ must sum to $l-k$.

Here is a coefficient proof. The extra term follows from (138) applied to $A h^2/2$ in $G_A$. The remaining contribution is linear in $h$. Take a monomial $v^{k+b}$ in $h$ and write $D=d-b$. In the $w$ substitution one can replace
$$
                   v'(w)(v(w)/w)^{k+b}
                  \quad\text{by}\quad
                   v'(w)(w/v(w))^{D+1}
$$
through the required order since $k+b+D+1=p$. Hence work first over the rationals with the latter expression, which is the change of variables in the extraction of $[v^D]$ with denominator $v^{D+1}$. In the resulting polynomial $R_l(A)$ the factor due to this coefficient change from $d$ to $D$ is $(d-A)_{\underline b}$. For $i=l-b\ge0$ the remaining factor is
$$
 [T^i]\left(\prod_{j=1}^{A-1}(1-jT)\right)
       \left(\sum_{a=0}^i (D-A)_{\underline a}
             [v^a]\left(\frac{1-e^{-v}}v\right)^A T^a\right).                 \tag{142}
$$
The product denotes polynomial continuation coefficient by coefficient via the power sums. Indeed at positive integral $A\le D$ expand
$\binom{AU}{A}(1-e^{-v})^A\exp(AUv)$
directly and compare at $v^D U^{D-i}$ with the expansion in $w$. After dividing by $\binom DA A^{D-i}/D!$ the direct expansion is (142) and the $w$ expansion gives the Stirling formula. For rigor in continuing to every $A$, both expressions are polynomials in $A,D$ over the rationals for fixed $i$. For the Stirling expression this follows from polynomial continuation of $\mathfrak s(D-j,D-i)$ at fixed offset by the same power sums. Equality for all $D\ge\max(A,i+1)$ at each positive integer $A$ gives the identity. Reduction at our $D$ is valid since the power sums and series through $i\le d-1$ use only denominators prime to $p$.

At $A=0$ the two parenthesized series in (142) both equal one. For $i>0$ the derivative of the first series at coefficient $i$ is $-B_i/i$ by differentiating the power sum $\sum_{j=1}^{A-1}j^i$ at zero. The second gives $\binom Di B_i/i$ by the logarithm of $(1-e^{-v})/v$. For $i=0$ the contribution comes from differentiating $(d-A)_{\underline b}$. Summation gives (141).

For example when $N=4$ put $R=r_2/r_0$, $b=(d-2)(d+1)/24$ and $c=-B_{p-3}/6$. For regular $p\ge23$, using [(26)](bernoulli.md) at $j=5$ and (25) at $j=3$ in (140) gives
$$
              \lambda=c R,\qquad
              c R^2-(1/d+1/(d-1))R+b=0 .
$$
In particular $R\ne0$. The condition at $j=1$ gives
$$
       \frac{\binom{d-2}2-1}{12}R
             -\frac{\binom d4-1}{120}+E_4/r_0=0.
$$
The only possible nonzero $E_4$ here occurs at $n=0,\ k=4$. Thus away from that case one has an explicit necessary equation in $d$ and one Bernoulli number, independent of the slope. More precisely $R=(d+1)(d^2-3d+6)/(120(d-1))$ since $d>8$. Substituting into the quadratic and multiplying by $86400d(d-1)^2/(d+1)$ gives a polynomial of degree at most six with nonzero constant term $4320$. For $p=17,19$ the same argument uses the common coefficient $h_{52}$ in place of $c$, since only the nonzero constant term of the resulting polynomial is needed. Thus there are at most seven choices of $d$ at index four including the exceptional $k=4$. A [matrix argument](slope-count.md) gives a uniform count at each even index.

## Reproduction

Run `python slope_moments.py` with python-flint and assertions enabled. The [comparison](slope_moments.py) uses both forms of $G_a$, two test series, every $2\le k<P$ and every prime 11 through 43. It checks 936 digits and 13,820 polynomial identities by direct expansion against (137), including the constant and linear coefficient formulas. It also checks the extreme $k=1,2$ finite sums at 1,778 arguments for primes through 131.

[Lean](SlopeMoments.lean) checks the high-degree precision inequality, the valuation-two scalar obstruction, the elimination at $N=2$ and several degree and multiplicity bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SlopeMoments.lean` from `notes/uniform-fermat/lean`. The trace argument, finite polylogarithm identity, power series, logarithm constraints and derivation of the multiplicity premise remain outside the formalization.
