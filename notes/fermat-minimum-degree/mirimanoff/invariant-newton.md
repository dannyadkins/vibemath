# The Newton polygon at every divisor of the constant term

Write $p=6r+1\ge13$ for a prime. The monic Cauchy–Mirimanoff invariant $T_p(J)$ has degree $r-1$, constant coefficient $r$, and all roots are negative real algebraic integers. The discriminant and factor estimates on the distinguished Fermat line can be studied using this invariant, since a degree-$d$ invariant factor gives one degree-$6d$ residual line factor. Tzermias identified an edge of width $\lfloor q/3\rfloor$ when $q\ge5$ divides $r$ to order one. The following argument gives the full polygon for every prime divisor and every valuation. [Tzermias, §4](https://doi.org/10.7169/facm/2012.46.1.2) · [Correspondence with the line polynomial, §2](https://doi.org/10.4153/CMB-2007-030-7)

**Proposition.** Suppose $q^h\Vert r$, $h\ge1$. Start the lower Newton polygon of $T_p$ at $(0,h)$. Visit $(m_i,h-i)$ for $1\le i\le h$, where
$$
 m_i=\begin{cases}
 \lfloor2^{i+1}/3\rfloor&q=2,\\
 (3^i-1)/2&q=3,\\
 \lfloor q^i/3\rfloor&q\ge5 .
 \end{cases}
$$
Finish horizontally at $(r-1,0)$ if $m_h<r-1$. The first two steps are collinear when $q=2$ and $h\ge2$. All other consecutive sloping steps have strictly increasing slopes. For $q\nmid r$ the polygon is horizontal.

For $q\ge3$, each sloping step gives exactly one irreducible factor over $\mathbb Q_q$, of degree $m_i-m_{i-1}$ with $m_0=0$, and this factor is totally ramified. In particular some rational factor of the line polynomial has degree at least $6(m_h-m_{h-1})$. For example, at $p=8233$ the three steps for $q=7$ have widths $2,14,98$. One rational line factor has degree at least 588. This is a statement about the largest factor. Small factors have the independent restrictions below.

**Proof.** Write $c_m$ for the coefficient of $J^m$. The invariant coefficient formula gives
$$
 \frac{c_m}{r}
  =\frac{2\prod_{j=1}^{2m}(2r-j)\prod_{j=1}^{m}(2r+j)}{(3m+2)!}.
$$
In particular multiplying by $D_m=(3m+2)!/(2(2m)!m!)$ gives the integer $\binom{2r-1}{2m}\binom{2r+m}{m}$. Whenever $2m<q^{v_q(2r)}$, the individual shifts $2r\pm j$ have exactly the valuation of $j$, and $v_q(c_m)=h-v_q(D_m)$.

For $Q=q^k$, the contribution to $v_q(2D_m)$ from $Q$ is
$$
 \left\lfloor(3m+2)/Q\right\rfloor-\left\lfloor2m/Q\right\rfloor-\left\lfloor m/Q\right\rfloor.
$$
It is zero or one. Indeed the sum of the residues of $2m,m$ plus two is less than $2Q$. Equality would require both residues to be $Q-1$, which doubling precludes. The contribution vanishes for $Q>3m+2$. [Lean remainder bound](FactorLifting.lean)

For $q\ge5$ the first index at which $v_q(D_m)$ can reach $i$ is $m_i=\lfloor q^i/3\rfloor$. Before that index $3m+2<q^i$. At the index itself, $3m=q^i-1$ or $q^i-2$, so adding two crosses a multiple of *every* $q^k$ for $1\le k\le i$. Each of those $i$ contributions is one. For $q=2$ the same count applies with $2^{i+1}$ in place of $q^i$, since the initial factor two in $2D_m$ must be removed.

For $q=3$ let $m_0=0$. If $m<3^{i-1}$ there are at most $i-1$ contributions. For $3^{i-1}\le m\le m_i$, write $m=3^{i-1}+u$. All contributions at $3^k$, $k<i$, are the same as for $u$. The additional contribution at $3^i$ is at most one. At $m=m_i$, it is one because $2m_i=3^i-1$. Since $m_i=3^{i-1}+m_{i-1}$, induction proves that $m_i$ is the first index reaching valuation $i$.

In each case $2m_h<q^{v_q(2r)}$, so all the asserted contact points attain the exact coefficient valuation. At intermediate integers $m_i\le m<m_{i+1}$ the coefficient has valuation at least $h-i$. After the last contact integrality and monicity suffice. The consecutive widths are increasing, with the indicated equality at two. This proves the polygon formula. A height-one edge of width $s$ supplies $s$ roots of valuation $1/s$. The ramification index of a root field must be divisible by $s$, and all its conjugates have the same valuation. This proves the local irreducibility and ramification statements.

**Corollary.** Let a monic rational factor of degree $d$ of $T_p$ have constant term $b$ and set $a=v_q(b)>0$. Then
$$
 2^{a+1}\le3d+2\quad(q=2),\qquad
 3^a\le2d+1\quad(q=3),\qquad
 q^a\le3d+2\quad(q\ge5).
$$
Indeed the sum of the $d$ largest root valuations is the vertical drop of the polygon through horizontal coordinate $d$. A factor with norm valuation $a$ requires a drop of at least $a$, hence $m_a\le d$. This also works for the collinear edges at two. In particular $b\mid420$ for $d=2$ and $b\mid4620$ for $d=3$. Positivity of $b$ follows from negativity of the roots. The [small-factor proof](small-factors.md) uses these finite lists as $p$ varies. More generally $b$ divides $\operatorname{lcm}(1,\ldots,3d+2)$ for every $d$.

There is also a restriction on the **unit part** of the constant term. For odd $q$ suppose $a=v_q(b)>0$ and $d=m_a$. Then $b\equiv D_d\bmod q^{a+1}$. In particular, when $d=4$ and $13\mid b$ one needs $b/13\equiv7\bmod13$. For degrees two, three and four the odd-prime congruences reduce the respective divisor lists from 24, 48 and 144 choices to 14, 27 and 65.

Indeed $d=m_a$ attains the full drop $a$ in the polygon. The factor $g$ therefore contains precisely the first $a$ edges and all its roots have positive valuation. Write $T_p=gH$. The coefficients of $g$ below degree $d$ are divisible by $q$. All coefficients of $H$ through degree $d$ have valuation at least $h-a$: if $a<h$, its first remaining edge has width $m_{a+1}-m_a>d$, so at most a proper fraction of its unit drop has occurred. If $a=h$, integrality suffices. The width inequality follows immediately from the index formulas for $q\ge3$. Thus $c_d\equiv H(0)=r/b\bmod q^{h-a+1}$ by comparing degree $d$ in the product. Also $D_d c_d/r\equiv1\bmod q$, since the two binomial products above reduce to $(-1)^{2d}$ and one term by term using $2d<q^h$. Together with $v_q(D_d)=a$ this gives the claimed residue.

The [Python check](invariant_newton.py) reconstructs the polynomials by the ternary recurrence, compares every coefficient to the binomial formula, and constructs the lower hull independently at every tested prime divisor. It includes $2^7,3^5,5^3,7^3,11^2$ in the tested constant terms. Run it with python-flint. The uniform polygon proof above is a manuscript argument.
