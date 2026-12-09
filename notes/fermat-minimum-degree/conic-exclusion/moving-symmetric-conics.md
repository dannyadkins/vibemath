# Moving symmetric conics of bounded coefficient height

Write $L=X+Y+Z$, $s_2=XY+YZ+ZX$, and consider the intersection of $C_b:s_2=bL^2$ with $X^p+Y^p+Z^p=0$. Let $p\equiv5\bmod6$ be prime and write $b=1/6+p\alpha$, $\alpha=A/B$ in lowest terms, $B>0$. Set $H=\max(1,|A|,B)$.

**Theorem (computer-assisted proof draft).** If $p>10^{30}H^4$ and $\alpha\ne1/6$, the intersection away from the standard conjugate pair is a single simple closed point of degree $2p-4$. For $\alpha=1/6$ the degree is $2p-10$ for every such prime $p\ge11$, by the [order-five contact calculation](symmetric-pencil.md). This theorem uses no conjectural height inequality.

Consequently, for **every integer $|b|\le p^{6/5}$ simultaneously**, and all sufficiently large primes $p$, the conic contributes no non-torsion point of degree at most $p-2$. More generally one may take $|b|\le g(p)$ for any $g(p)=o(p^{5/4})$. For $p\equiv1\bmod6$ the local lower bound is already $p-1$. For $p\equiv5\bmod6$ the generic case $6b\not\equiv1\bmod p$ already gives a single residual point. In the remaining case $\alpha=((6b-1)/p)/6$ has $H\le\max(6,(6|b|+1)/p)$. For rational $b=u/v$ in lowest terms, $v>0$, the same argument works uniformly in the ranges $v=o(p^{1/4})$, $|u|=o(p^{5/4})$, since then $B\le6v$ and $|A|\le(6|u|+v)/p$ in the exceptional congruence class.

## A denominator bound for the invariant

Put $a=1/6-\alpha$, a nonzero $p$-adic unit since $0<|B-6A|\le7H<p$. A splitting would give a rational invariant $c$ of a six-element permutation orbit, as in the [fixed-conic proof](fixed-symmetric-conic.md). Its coordinates, scaled to have sum one, have pair sum $b$ and product $c$. Write $N_p$ for their power sum and $m=(p-2)/3$. Thus $N_p(c)=0$ and $N_p/p=\sum_{r=0}^m C_r(p,\alpha)c^{m-r}$, where
$$
 C_r(T,\alpha)=\sum_{i+2j=3r+2}
 \frac{(-1/6-\alpha T)^j}{i!j!}
 \prod_{h=1}^{i+j-1}\left((T-2)/3-r+h\right).
$$
The leading coefficient of $N_p$ is $p^2a$. Frobenius gives $N_p\equiv1\bmod p$ as a polynomial in $c$. If $v_p(c)\le-2$, its leading term has strictly least valuation, since all other positive-degree coefficients are divisible by $p$ and $m\ge3$. Therefore $v_p(c)=-1$ and $V=apc$ is a $p$-adic unit.

At any other prime $q$, let $h=v_q(6B)$, $u=v_q(a)\ge-h$. The coefficient at index $r$ from the top in $N_p$ has valuation at least $-(2r+1)h$. Indeed the power sum is an integer polynomial in the elementary symmetric functions and its degree in $b$ at this index is at most $\lfloor(3r+2)/2\rfloor$. The leading coefficient has valuation $u$. If $s=-v_q(c)>\max(u,0)+3h$, each term at index $r\ge1$ has valuation greater than the leading term by at least $rs-(2r+1)h-u>0$. This is impossible at a root. It follows that $v_q(V)\ge-4h$, so $(6B)^4V$ is an integer.

For $r\ge1$ one has $j\le2r$, $|b|\le p(1+|\alpha|)$ and the product in $C_r(p,\alpha)$ is at most $p^{3r+1-j}$ in absolute value. Summing $1/(i!j!)$ gives less than eight. If $|c|>20\max(1,|a|^{-1})(1+|\alpha|)^2p^3$, the absolute sum of the ratios of the lower terms to the leading term is at most $8\sum_{r\ge1}20^{-r}<1$. Here one uses $|a|\max(1,|a|^{-1})^r\ge1$. We conclude that
$$
 |V|\le20(1+|\alpha|)^3p^4,\qquad B^4|V|\le160H^4p^4.
$$

## An exact equality from five digits

In $\mathbb Q[\alpha][[T]]$ modulo $T^6$ solve
$$
 V(T)=-\sum_{r=1}^6(aT)^{r-1}C_r(T,\alpha)V(T)^{1-r},
 \qquad V(0)=1/1620 .
$$
The right side has the stated constant and its dependence on $V$ gains a power of $T$. The digit $V_j=[T^j]V$ is a polynomial in $\alpha$ of degree at most $j$. Indeed every occurrence of $\alpha$ on the right carries a power of $T$, and the class of series with this degree bound is closed under multiplication and inversion at a nonzero rational constant.

At $T=p$ one has $V\equiv\sum_{j=0}^5p^j V_j(\alpha)\pmod{p^6}$. This follows by substituting $c=V/(ap)$ in the exact power sum and using the same contraction on units with the prescribed residue. All positive-degree coefficients of $N_p/p$ are integral at $p$, and the constant loses only one digit. Terms with $r\ge7$ therefore vanish modulo $p^6$, including the constant since $m\ge8$. The factorials in the first six rows and the constant $1/1620$ have no denominator prime in this range.

Let $d_0$ clear all coefficient denominators of $V_0,\ldots,V_4$ and take $S_4=\sum_{j=0}^4p^jV_j(\alpha)$. Then $d_0(6B)^4(V-S_4)$ is an integer divisible by $p^5$. For each digit $B^4|V_j(A/B)|\le\|V_j\|_1 H^4$. The [exact verifier](symmetric_exception.py) checks
$$
 6^4d_0\left(160+\sum_{j=0}^4\|V_j\|_1\right)<10^{30}.
$$
Thus the integer has absolute value below $p^5$ and $V=S_4$ exactly. The next digit gives $V_5(\alpha)\equiv0\bmod p$. Interpolation over the rationals at $\alpha=0,1,\ldots,5$ in the same verifier gives $V_5(X)=(6X-1)^2 R(X)$, where $R$ is a cubic with no rational root. Its denominator and the sum of the absolute coefficients of its integral numerator are both below $10^{30}$. The factor $6A-B$ is a unit at $p$. Consequently $B^3\operatorname{num}(R)(A/B)$ is a nonzero integer divisible by $p$, of absolute value less than $10^{30}H^3<p$. This contradiction proves the theorem.
