# Two further equations without a reference point

**Research draft.** Use [the binomial coordinates](poles.md) for a rational logarithm digit $z=(z_i)$ as in [the first calculation](README.md#the-three-linear-constraints). Put $u=1/(1+r)$ modulo $p$, $a=i$, $b=[ri]$, $q=a+b$, with $i\in I_r$. For each integer $t$ write
$$
 W_t(z)=\sum_{i\in I_r}\binom qa q^t z_i .
$$
For every regular prime $p\ge17$ and **every** $1\le r\le p-2$, the proposed fourth equation is
$$
                          W_{-3}(z)=0 .                                      \tag{25}
$$
For regular $p\ge23$ the proposed fifth equation is
$$
                   6 W_{-5}(z)+B_{p-3}u(1-u) W_{-2}(z)=0 .                  \tag{26}
$$
Here $B_j$ denotes the Bernoulli number. The proof uses the first two descents, including the local arguments of [the two-step calculation](six.md). It does not need the existence of a rational point giving a prescribed leading unit. The arithmetic arguments require independent review.

## Local interpolation

Keep $P=p-1=2g$. Put
$$
 H(T)=\prod_{i\in I_r}(1-T/i),\qquad
 F_z(T)=\sum_{k=-1}^{g-2} z'_k T^{k+1},
 \qquad F_z(i)=i z_i/C_i.
$$
Thus $z'_k$ is the original digit coordinate at $k$. The Lagrange formula from [equation (20)](poles.md#a-binomial-identity) gives the exact series
$$
             [T^{k+1}] F_z(T)/H(T)=-u^{-k} W_{-k}(z)\quad(k\ge-1).           \tag{27}
$$
Since $I_r$ and $-I_r$ partition the nonzero residues, $H(T)H(-T)=1-T^P$. Thus $\log H$ through degree six has only odd terms. Its cubic term is
$$
 l_3=-\frac13\sum_{i\in I_r}i^{-3}=\frac{r(1+r)}3 B_{p-3}\ne0.              \tag{28}
$$

Here is a derivation. For $s=1,r,-(1+r)$ write $[si]=si-p\lfloor si/p\rfloor$. Since the sum of the three $s$ is zero, the indicator in (20) is $2+\sum_s\lfloor si/p\rfloor$. For $m=p-3$ compare the sums of the $m$th powers of $[si]$ and $i$ over $1\le i<p$ modulo $p^2$. Faulhaber's formula gives $\sum i^m\equiv p B_m\bmod p^2$, since the Bernoulli numbers through $m$ have $p$-integral denominators. Equivalently this integrality follows by their defining recurrence. The binomial expansion gives
$$
 \sum_{i=1}^{p-1}i^{-3}\lfloor si/p\rfloor
  =\frac{s^m-1}{m s^{m-1}}B_m=\frac{s-s^3}{-3}B_m\pmod p .
$$
Summing proves (28). Regularity supplies the nonvanishing.

## The local direction

There is a local invariant class $L$ of depth at least $g-1$ whose logarithm is integral with digit $D$ satisfying, after common rescaling,
$$
 F_D(T)=T^g+c\sum_{n=0}^{g-1}(-Q)^n T^n/n!-H(T)/[T^g]H,
 \qquad Q=(f(t_*)^{p-1}-1)/p\bmod p .                                       \tag{29}
$$
We show that $c=1/[T^g]H$ and $[T]\log H=-Q$ below. Depth here and below is in the free local quotient.

If $Q\ne0$ take [the deep direction (7)](six.md#a-local-class-at-depth-at-least-g-1). Its digit divided by $C_i$ is $i^{g-1}(1-\epsilon J_i)$, where $\epsilon$ is the sign there. For $1\le j\le g$,
$$
 [Z^{P}](1+Z)^{i-1}\log(1+Z)^j
   = j![S^j]\binom{i-1+S}{P}
   = (-1)^{j+1}j! i^{-j}.
$$
The first identity is the formal binomial identity in degrees below $p$. For the second use $\binom{i-1+S}{P}=1-(i+S)^P$ modulo $p$, by the roots and leading coefficient. At $j=0$ the coefficient is zero. Expanding $J_i$ now gives (29) with $c=\epsilon(-1)^g g!Q^{-g}$. Subtraction of the final multiple of $H$ simply interpolates the degree-$g$ expression by one of degree below $g$.

If $Q=0$ use the [extra local graph](poles.md#all-quotient-parameters-at-regular-primes), now with $k=g-1$. Thus $t=t_*+\pi^{g+1}Y$ and the argument of the exponential has valuation at least two. Integrate from zero to one, project to character $1-g$ and multiply by the endomorphism $\pi^{g-1}$. The degree-$j$ coefficient in the normalized integrand has valuation at least
$$
 j(g+1)-P\lfloor j/2\rfloor-P v_p(\lfloor j/2\rfloor!)\ge j/2 .
$$
Besides the constant term only $j=p-1$ can survive integration. For $p\mid j+1$ with $j+1\ge2p$ and valuation one we have $j/2>P$. For valuation $b\ge2$ use $(p^b-1)/2>bP$. At $j=p-1$ the only term of valuation $P$ uses all $g$ copies of the quadratic term of $f(t)/f(t_*)-1$. Indeed with fewer than $g$ factors the denominator loss is at most $(g-1)P$. Write $\beta=f''(t_*)/(2f(t_*))$. The surviving factor relative to the constant term is
$$
                 -(-\bar\beta)^g i^g/g! .
$$
The minus sign outside is $\pi^P/p$, and the other signs come from $\pi^{2g+2}/p=-\pi^2$. As in the calculation at smaller $k$, the leading term survives the character projection, and the endomorphism supplies $i^{g-1}$. Multiplication by $i$ in $F_D(i)$ gives $i^g-(-\bar\beta)^g/g!$ since $i^{2g}=1$. This proves (29) also in this case.

For either construction the first three coordinates of $D$ are zero. Indeed apply the integral logarithm basis argument to $pL$, whose free depth is at least $P+g-1$. A first nonzero coordinate at $k=-1,0,1$ would give exact depth $P+k$ by [the local construction](README.md#the-three-linear-constraints). Comparing constant and linear terms in (29) now proves the assertions about $c$ and the linear term of $\log H$. In particular, writing $l_5=[T^5]\log H$,
$$
 F_D/H=c(-l_3 T^3-l_5 T^5+l_3^2 T^6/2)\bmod T^7 .                        \tag{30}
$$
The term $T^g$ has no effect here since $g\ge8$. Thus $D'_2=-c l_3\ne0$ and $D'_3=-Q D'_2$.


## Global restrictions

Let $E$ be a rational class as in the statement and $n\ge1$ its chosen logarithm level. Form $R=z-(z'_2/D'_2)D$. Its coordinates up to index two vanish. In local logarithms this subtraction is realized by removing the corresponding integer multiple of $p^n L$, of depth at least $nP+g-1$. The class $B_3$ of the first calculation has exact depth three by [evaluation of $1-t$](fourth.md), including for the extra graph by the same explicit endpoint ratio as for $k=1$. In the latter case $P-3\ge2$ and the character is disjoint from local torsion modulo $\pi$. Thus if $R'_3\ne0$, the original class $E$ has exact depth $nP+3$. This contradicts the odd-depth exclusion at a regular prime. Hence $R'_3=0$ and (27), (30) give (25).

For the next equation take $p\ge23$. Use the [second evaluation](six.md#a-two-step-descent-on-small-disks) $\kappa_2$ at $k=2,4$. The global vanishing there applies equally at $k=2$, since the output character $-3$ is odd and different from one. The local graph calculation gives **the same two coefficients** $\alpha,\beta_0$ at both indices with $\beta_0\ne0$. Indeed write $h_k=g-k-1$ for the endpoint exponent and $m_k=g+h_k$. On the wild graph take the two opposite endpoints $\pm \pi^{h_k}s$ as in that calculation. On the extra graph use the single parameter $Y=(t-t_*)/\pi^{g+1}$ and endpoints $\pm\pi^{h_k}$, which give $t-t_*=\pm\pi^{P-k}$. Divide their difference by two in the completed module. The leading logarithm scalar remains the same for all the $k$ in use.

On either disk the valuation bound for an odd logarithm term of index $j\ge3$ is $jh_k-Pv_p(j)>m_k$. For $j<p$ use $3h_k>m_k$ since $g>10$. For $j\ge p$ use $P v_p(j)\le j-1$. The linear term is projected at $m_k$ so its coefficient after removing the endpoint factor always uses the character $g$ in the same derivative. This gives $\alpha$. Evaluation on $\pi Y_{k+1}$ is a fixed nonzero multiple of the first evaluation on $Y_{k+1}$, giving $\beta_0$ with the same normalization. Here $Y_j$ denotes the projected point class as in the first calculation.

For the first use, take the digit $D$ and divide the corresponding class in the free quotient at depth two, using $pL$ at level one. The result is zero modulo $\pi^2$ in that quotient. Consequently the combination $D'_2 Y_2+D'_3\pi Y_3$, up to a nonzero scalar, is zero modulo $\pi^2$ there. In the original module it may differ from a multiple of $\pi^2$ by torsion of character $-2$. All local torsion is global here, so $\kappa_2$ kills that discrepancy too. This gives $\alpha D'_2+\beta_0 D'_3=0$.

For the second use the original $E$ has depth at least $nP+4$. It can be divided globally in the free quotient by [saturation](../twentynine/cyclotomic-depth.md). Its character-$-4$ lift modulo $\pi^2$ is proportional to $R'_4 Y_4+R'_5\pi Y_5$. Indeed the removed local term has depth at least $g-5\ge2$ after division, earlier digits gain a period, and the torsion has no character $-4$. Global vanishing gives $\alpha R'_4+\beta_0 R'_5=0$. Together these equations give $R'_5=-Q R'_4$. Thus $[T^6]F_R/H=0$. By (30) the ratio of the coefficients in degrees six and three of $F_D/H$ is $-l_3/2$. This gives
$$
 W_{-5}(z)=-(u^3 l_3/2) W_{-2}(z)
$$
by (27), which is (26).

## More nonsplit clusters

For regular $p\equiv5\bmod6$ the [standard-disk result](poles.md) now holds through **$h=9$** at each sixth root. For $h\le4$ use that result directly. For $5\le h\le9$ we have $p\ge17$. Use (25), or equivalently $t=-3$ in (21)–(24). For the first two cusps the finite pole orders are bounded by $\max(s_X-3,0),\max(s_Y-3,0)$, with growth at infinity at most two. The correction inequality still gives strictly lower order than a compulsory high pole at $m$. At the third cusp the degree bound is $s_Z-1$ for nonempty support. At a sixth root column $s$ the formula is $(u-w^p)^s B_{s-3}(w;u)$. For $s=0,1$ these are polynomials of degree at most two, by integrating (23) backwards with value zero at $x=0$. Indeed $B_{-1}$ is independent of $u$, and each further integration adds at most one degree in $u$ since the $x$-degree stays below $p$. For $s=2$ the column vanishes. For $s\ge3$ its pole order is $2s-5$ and its growth at infinity at most two. The total pole bound is
$$
 (s_X-3)_++(s_Y-3)_++\max(2,s_Z-1)+4h-14 < p-2 .
$$
To check the strict inequality, the first three terms sum to at most $\max(2,p-6-2h-1)$ since $s_X+s_Y+s_Z\le p-6-2h$. If the maximum is two, use $p\ge 2h+6$ and oddness for $h\le8$. For $h=9$ use $p\ge29$ by the residue class. The other branch follows from $h\le9$.

The resulting identity rules out corrections, kills all $s\ge3$ at the sixth roots and leaves at most the first three columns at each cusp. Apply the last two tests of [the nonsplit proof](poles.md#the-pole-count) with each cluster length truncated to three. They force all remaining digits to vanish. This argument does not exclude arbitrary sixth-root multiplicities.


## Checks

Run `python bernoulli.py` with python-flint. It verifies the interpolation identities, (28), the first two odd equations on the deep direction, and the same equations on the standard pair where the integral is available. It compares the deep formula with [the original implementation](fourth.py) at 603 wild parameters for $p=31,41,47,59,61,83,97,101,127$ and checks the extra endpoint factor separately. The sample includes irregular primes as arithmetic checks only.

Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Bernoulli.lean` from `notes/uniform-fermat/lean`. [Lean](Bernoulli.lean) checks the scalar identities yielding (25) and (26) from the reference data, the half-interval precision inequality and the extended pole budget. It assumes the arithmetic and interpolation inputs.
