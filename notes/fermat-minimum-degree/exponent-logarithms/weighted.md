# Small systems for the exterior regulators

**Research draft.** In a nonexceptional equation [(96)](lifted.md) of index $n$, at most $\lfloor(n-4)/4\rfloor$ entries of an alternating form are needed. Other pairs in the same character usually make the system much larger. We eliminate all of them by summing two families of symbols with polynomial weights. The resulting matrix for a fixed $n$ is rational and independent of $p$ before reduction. The [Hecke calculation](hecke.md) gives an exact rank criterion after enlarging the set of auxiliary symbols. The analytic and arithmetic arguments below require independent review.

## The weighted equations

Use $P=p-1=2g$, $8\le n\le p-3$ even, $d=n-2$, $m=P-d=2j$, $t=g+j$. Assume the global coordinates of [the unit calculation](lifted.md) exist. For the arithmetic use of the regulator assume $p\nmid B_n$. For the two [real unit families](irregular-four.md#two-families-of-symbols), write $x=X_h$ or $x=-\eta_h/\eta_1$, with $2\le h\le g$. Write $X_i,Y_i$ for the global coordinates of $x,1-x$ on $e_{2i}$, $1\le i<g$. As polynomials of $h$, they are
$$
 X_i=c_{2i}(h^{2i}-1),\qquad
 Y_i=c_{2i}\left(\lambda_{2i}\frac{(h+1)^{2i}+(h-1)^{2i}}2-1\right),
$$
where $(c_k,\lambda_k)=(1,1)$ or $((4^k-2^k)/2,2^{1-k})$ respectively.

For each even $2\le z<d/2$, take the sum with weights $-2h^z$. On the exterior coordinates this extracts the coefficient of $h^{P-z}$. Indeed the summand is even and the wedge vanishes at $h=\pm1$. After including the weight the degree is less than $2P$ and there is no constant term. So all pairs $2i+2i'=m$ disappear. For each even $2\le a<d/2$ put $b=d-a$. On $e_{P-a}\wedge e_{P-b}$ the entry is
$$
 c_{-a}c_{-b}\left(
 \lambda_{-b}\left[\binom{d-z}b-\binom zb\right]
 -\lambda_{-a}\left[\binom{d-z}a-\binom za\right]
 -\mathbf1_{z=a}+\mathbf1_{z=b}
 \right).                                                                   \tag{102}
$$
In fact in the product of the first coordinate of index $P-a$ with the second of index $P-b$, the two binomials come from $\binom{P-b}{a-z}$ and $\binom{P-b}{P-z}$ respectively, interpreted as zero outside the usual ranges. Use the negative binomial identity for even lower index and subtract the constant correction at $z=a$. Antisymmetrizing gives (102).

The right hand side is the same weighted sum applied to [(13)](ninth.md#computing-the-analytic-function). Thus full column rank gives the required regulator entries in this orientation. It proves the existence of the symbol combinations needed in the [depth test](irregular-four.md#the-bound-on-the-increase-of-depth) as well, since linear combinations of the weighted rows can isolate every such wedge in the global basis.

## Eliminating high power series coefficients

Here is a formula without series reversion. Set $Q(v)=(v^{p-1}-1)/p\bmod p$ for rational $p$-units. For each of the two families use the following formal linear combinations of positive rational numbers:
$$
\begin{array}{c|cc}
 & X & Y\\ \hline
 1 & [h]-[1] & ([h+1]+[h-1])/2-[1]\\
 2 & E(h)-E(1)& E((h+1)/2)+E((h-1)/2)-E(1)
\end{array}
\qquad E(v)=([4v]-[2v])/2 .
$$
For $i>0$ evaluating $[v]\mapsto v^{2i}$ gives $X_i,Y_i$. For $i\ge0$ evaluate instead by $[v]\mapsto v^{2i}Q(v)$ to obtain $\widetilde X_i,\widetilde Y_i$. Put
$$
 D_i=-2 B_{2i}/(2i)!,\quad
 U_i=D_i\widetilde X_i,\quad V_i=D_i\widetilde Y_i,\qquad
 L_i=-D_i X_i/(2i),\quad R_i=-D_i Y_i/(2i)
$$
for $i<g$, using the last two formulas only at $i>0$. Then the weighted right hand side can be computed by summing
$$
 \frac{g}{jt}\sum_{i=0}^{j-1}(j-i)(U_i R_{j-i}-V_i L_{j-i})
 -\sum_{i=j+1}^{g-1}\frac{t-2i}{2t}L_i R_{t-i} .                               \tag{103}
$$
The replacement is asserted after weighting. Individual unweighted regulator values need not agree with (103).

### Choice of lifts

Use a formal variable $T$ evaluating to $\pi$ here, so the even series use $T^2$ in place of the variable of (13). We can use an integral lift $A(T)$ of $\zeta$ with
$$
 \log A(T)=(1-\epsilon)T+T^p/p+\cdots,\qquad \epsilon\in p^{p-1}\mathbb Z_p,
$$
where the next degree is $p^2$. Indeed the exponential of $\sum_{l\ge0} T^{p^l}/p^l$ is integral by the formal product $\prod_{p\nmid a}(1-T^a)^{-\mu(a)/a}$, as seen by taking logs. Its log at $\pi$ is $\epsilon\pi$ with $\epsilon=\sum_{l\ge2}\pi^{p^l-1}/p^l$, since the first two terms cancel. The valuation of each summand in $\mathbb Q_p$ is $(p^l-1)/P-l\ge p-1$. Multiply the series by $\exp(-\epsilon T)$ to get $A$. Its value has zero log and agrees with $\zeta$ modulo $\pi^2$, hence equals $\zeta$ by injectivity of the log at depth two.

Substitute this lift in the two expressions for $x$, taking $1-x$ by subtraction. These are integral even series with unit constants. Their factorization into the corresponding terms indexed by $[v]$ above holds for formal logs: use
$$
 \frac{A^v+A^{-v}-2}{A+A^{-1}-2}
 =\left(\frac{\sinh(v\log(A)/2)}{\sinh(\log(A)/2)}\right)^2 .
$$
The difference of two coshes gives the second entry of family one, and $2\cosh(v\log A)$ is the quotient of the sinhes at $2v$ and $v$ in the doubled-angle identity. This gives the indicated $E(v)$, with the constant factor accounted for by the constant logs. In particular the constant logs divided by $p$ are $U_0,V_0$, also directly from the constants $(h^2,1-h^2)$ and $(-1,2)$.

Write $b_k=2B_k/(k\,k!)$ for positive even $k$. The positive-degree log series for the displayed ratio is $\sum_{k>0\ {\rm even}} b_k(v^k-1)(\log A)^k$, by logarithmic differentiation. Thus the low log coefficients through degree $2g-2$ are $L_i,R_i$. At degree $P+2i$ for $1\le i<g$ a single ratio gives, writing $c=1-\epsilon$,
$$
 b_{P+2i} c^{P+2i}(v^{P+2i}-1)
 +\frac{2i}{p} b_{2i}c^{2i-1}(v^{2i}-1).
$$
This expression is integral since the formal log in the even variable has index $g+i<p$. Choose $v$ with $v^{2i}\ne1\bmod p$. It follows that $p b_{P+2i}$ is integral and reduces to $-2i b_{2i}=D_i$. Splitting $v^{P+2i}-1$ as $(v^{2i}-1)+v^{2i}(v^P-1)$ now gives at this index
$$
                 C_i(v^{2i}-1)+D_i v^{2i}Q(v)
$$
modulo $p$, for a common $C_i$. At $i=0$, $p b_P=-2\bmod p$ by Wilson and $pB_P=-1\bmod p$ (equivalently use the Bernoulli recurrence at index $P$). Thus the two high logs at index $g+i$ are $U_i+C_i X_i,V_i+C_i Y_i$ for $i>0$, and $U_0,V_0$ at $i=0$. The linear combinations of $v^{2i}-1$ give the stated coordinates since each formal combination has total coefficient zero.

### Collecting the terms

In (13) each high first log at $g+i$, $0<i<j$, pairs with the low second log at $j-i$ with coefficient
$$
 \frac{j-2i}{2j}-\frac{t-2(g+i)}{2t}=\frac{g(j-i)}{jt}.
$$
The other order gives the negative coefficient. At $i=0$ the constant log contributes as well, giving $1/2-(t-2g)/(2t)=g/t$. Every term with $C_i$ is a multiple of a low wedge eliminated by the weights, as is the separate term $[1,j-1]/j$ in (13). The terms with both indices below $g$ in the convolution of length $t$ are the last sum in (103). This proves the formula.

## Implementation

Run `python weighted.py` with python-flint, a C++17 compiler and assertions enabled. The [solver](weighted.cpp) uses (102) and (103), with interval reductions during elimination to keep unsigned entries below $2^{32}$. Its range check is $p\le12000$. Convolutions before division are bounded by $2p^4$ in signed 64 bits, and Fermat quotients use modular products below $p^4$ once the base is reduced modulo $p^2$. All returned solutions are tested against every input row. When the matrix has deficient rank the program skips it. The [comparison](weighted.py) checks the resulting rows of (96) against `equations` on the two original families for the primes from 11 through 173. All 1,353 returned rows agree. See [the arithmetic application](arithmetic.md) for larger inputs.

[Lean](Weighted.lean) checks the unique exponent for extraction, the rational factors after collecting the high terms and the projected rank implication in the application. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Weighted.lean` from `notes/uniform-fermat/lean`. The series, the symbol comparison, the construction of the matrices and the numerical ranks are outside Lean.
