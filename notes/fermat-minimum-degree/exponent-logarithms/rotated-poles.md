# Rotating the Laurent expansion at a sixth root

**Research draft.** Let $p\equiv5\bmod6$ be regular, and consider a noncuspidal closed point of degree $d\le p-2$ whose reductions are all at the two sixth roots on $X^p+Y^p+Z^p=0$.

* Its Galois orbit contains all coordinate permutations if $p\le64058$ or $d\le48055$.
* If the orbit already contains the cyclic permutations, it suffices that $p\le64108$ or $d\le48101$.

Thus in a field with only one place over $p$, a nonstandard point in the first range requires even residue degree and ramification divisible by three, as in [the field argument](cusp-parity.md#what-the-missing-component-means). A stronger exclusion for smaller degrees is in [the common divisor calculation](edge-gcd.md).

The estimates below are uniform in $p$. In the notation of [(190)](cusp-parity.md#two-polynomial-descriptions) a failure needs
$$
  p\ge4s+5+e,\qquad R\ge(3s+2+e)/2,\qquad
       3(e+7)(e+8)\ge (s+10+e)/2                                      \tag{227}
$$
for some even $e\ge0$. This adds a term growing at least as $\sqrt{s/6}-8$ to the earlier pole count. The proof also gives a longer interval of zeros in a finite transform. It leaves the component fixed by all permutations open. The arithmetic inputs and deductions require review.

## The rational function at the cusp

In case of failure compare the orbit with its image under a transposition changing it. Use the [first differing digit](rigidity.md#the-first-differing-digit) as in [the odd derivative argument](cusp-parity.md). We can assume $p>48005$ by [the integer test](edge-gcd.md). Let $s,R$ be the minimum and maximum occupied column indices. We have
$$
          16002\le s\le R\le d/2-1,\qquad s\text{ even},\qquad
          2R+s+3\le p .
$$
Write $w^2-w+1=0$, $w'=1-w=w^p$, $\delta=w-w'$. Use $a_r,b_r$ for the two sets of normalized coefficients in [(72)](obstruction.md). For some phase $q\in\{0,1,2\}$, the list
$$
         c_r=\mathbf1_{2r\equiv q}a_r+\mathbf1_{-1-2r\equiv q}b_r
              \qquad(\text{modulo three})
$$
is nonzero. Indeed a zero list for every phase implies [(195)](cusp-parity.md#what-the-missing-component-means), incompatible with the change of sign under the chosen transposition. Crucially, **at least one residue class of $r$ is missing**. For $q=1$ only $r\equiv2$ can occur, and for the other phases precisely that class is absent from the permitted indices.

Set $\theta=v\,d/dv$, $x(v)=wv/(w'+wv)$, and
$$
 L(v)=\sum_{r=s}^R c_r(-\delta)^{-r}\theta^{r-s}x(v),
 \qquad J(v)=L(v)-L(1/v),\qquad
 h=1+\max_{c_r\ne0}r-s .
$$
Then $J$ has poles of order $h$ at $w,w'$, and no others. It has a zero of order at least $s+3$ at one by [(193)](cusp-parity.md#a-rational-function-and-its-reflection) and vanishes at minus one. Consequently
$$
  J(v)=\frac{(v-1)^{s+3} A(v)}{D(v)^h},\quad
  D(v)=v^2-v+1,\qquad
  \deg A\le 2h-s-3=e+1,\qquad e=2h-s-4\ge0 .                              \tag{228}
$$
Here $A(w)A(w')\ne0$. The bounds on $h$ give $2h<p$ and $h+3<p$.

## Three rotations

Choose a primitive cube root $\rho$ in the quadratic field. It lies outside $\mathbb F_p$. Use the three substitutions
$$
                   v_i=w\exp(\rho^i T),\qquad i=0,1,2 .
$$
Use the exponential through degree $p-1$, viewed as a polynomial. All series assertions below use only orders for which this truncation suffices.

At $v=w\exp X$ we have $x(v)=\exp(X)/(\exp(X)-1)$ with principal part $1/X$, and $\theta$ becomes $d/dX$. In particular the principal part of $\theta^a J(w\exp X)$ for $0\le a\le2$ is
$$
    \sum_r c_r(-\delta)^{-r}
            (-1)^{r-s+a}(r-s+a)!\,X^{-(r-s+1+a)}.                           \tag{229}
$$
One may first compute in characteristic zero and reduce the principal part. Only the exponential through degree $h+2$ can affect these coefficients since a rational function with pole order $b$ uses the series of the new coordinate through degree $b$ for its principal part. The reflected term is regular there.

Form the three columns with entries $\rho^{ia}(\theta^a J)(v_i)$, $a=0,1,2$. Each negative power from index $r$ in column $i$ carries the same factor $\rho^{-i(r-s+1)}$ in all three rows. Since one residue class is missing, a fixed linear combination with coefficient one on column zero is regular in all rows. Indeed take weights $\rho^{i(r_*-s+1)}$ for a missing class $r_*$. Replace column zero by this combination. The determinant is unchanged. Its pole order is at most $(h+2)+(h+1)$, since only two columns contribute poles.

Normalize each column by multiplication by
$$
                           D(v_i)^{h+2}/(v_i-1)^{s+1}.
$$
The determinant now has order at least $h+3$ at $T=0$. Before substituting, the normalized entries are polynomials of degree at most
$$
                             H=2h-s+3=e+7 .
$$
Indeed each differentiation can decrease the order at one by at most one and increase each pole order by at most one, and $\theta$ preserves regularity at infinity.

We claim that the normalized polynomial determinant **does not vanish identically** on $v_0v_1v_2=-1$. Set $v_0=w$. Only the last entry in column zero survives, and it is nonzero by the pole order and $h(h+1)\ne0$. Set $v_1=t,\ v_2=w^2/t$. After removing nonzero rational factors the remaining minor becomes
$$
               \rho^2 \frac{\theta J}{J}(w^2/t)
                  -\rho \frac{\theta J}{J}(t).
$$
At $t=1$ its residue is $-\rho^2 b-\rho a$ with $a=\operatorname{ord}_1J$ and $b=\operatorname{ord}_{w^2}J$. Here $0<a\le2h<p$ and $0\le b\le2h<p$ since $w^2$ is neither pole. The residue cannot vanish by $\rho\notin\mathbb F_p$. This proves the claim.

Modulo $T^p$ we have $v_0v_1v_2=-1$. Upon replacing $v_2$ by $-1/(v_0 v_1)$, the monomials have exponent pairs
$$
                     (i-k,j-k),\qquad 0\le i,j,k\le H .
$$
Subtracting the minimum index leaves an equivalent triple with minimum zero, so there are $(H+1)^3-H^3=3H(H+1)+1$ distinct pairs. If this is at most $h+3$, then $2H<p$. The corresponding frequencies $i-k+\rho(j-k)$ are distinct in the quadratic field. Substitution gives a nonzero linear combination of the corresponding truncated exponentials, with at least one nonzero scalar coefficient by the preceding claim. Its first $h+3$ Taylor coefficients cannot all vanish by the Vandermonde determinant. This contradicts the order bound. Therefore
$$
                          h+3\le 3H(H+1).
$$
This is the last inequality of (227). The first two follow from $h\le R-s+1$. For $s\ge16002$ we have $H\ge53$ since $H$ is odd and $3\cdot51\cdot52<8006$. Hence $R\ge24027$ and $p\ge64059$, proving the first assertion.

## Two rotations

If the orbit is stable under cycles then the difference under a transposition is also fixed by cycles since they form a normal subgroup. By the [cycle weights](cusp-parity.md#what-the-missing-component-means) every occupied index is two modulo three. Thus $s\ge16004$ and [(177)](edge-gcd.md#a-necessary-common-divisor) gives $2R+s+5\le p$. Only phase one occurs.

Use just the first two columns and first two rows in (229). A multiple of one column cancels the entire principal part of the other, since the active class is unique. Normalize by $D^{h+1}/(v-1)^{s+2}$. The resulting determinant has order at least $h+1$, with degree at most $H'=2h-s$ in each variable. It is nonzero before substitution by setting $v_0=w$, leaving a nonzero multiple of the normalized $J(v_1)$. The same argument with frequencies $i+\rho j$ yields
$$
                              h+1<(H'+1)^2 .                                \tag{230}
$$
Thus $H'\ge90$ by parity, $R\ge24050$, and $p\ge64109$.

## Extending the odd equations through negative derivative orders

There is a further restriction on the coefficients in (228), independent of the determinant argument. For each phase put
$$
 Q(K)=\sum_r c_r(-\delta)^{-r}K^r,\qquad
 U(k)=(w')^k Q(k)-(w')^{p-k}Q(-k)\quad(1\le k\le p-1).
$$
Interpolate $U$ on $\mathbb F_p^\times$ in degrees $0,\ldots,p-2$. Then
$$
       U(K)\in\operatorname{span}\{K^j:2s-1\le j\le p-4,\ j\text{ odd}\}.
                                                                            \tag{231}
$$
This doubles the length of the original run of odd moments up to a bounded difference. It applies also when $p$ is too large for (227) to exclude the phase.

Indeed take any odd $3\le j\le2s-3$. The [extended equations (118)](cusp-jets.md#longer-homogeneous-relations) apply since $3s+3\le p$ and $3B+14\le p$. In the normalization of [(192)](cusp-parity.md#recovering-odd-rows-at-the-three-omitted-parameters) use the low columns as in [the parity calculation](homogeneous.md#parity-at-either-end). We claim that there are **no terms at positions $s-3,s-2,s-1$** after reduction modulo $Z^{p+1}-1$.

Write $l$ for an input index, using $l=j$ on the left, and $t$ for a shift of size $0\le t\le j-l$. At $r\ge l$, the powers before taking representatives are $r+i+t,p+l-r-i+t$ for $0\le i\le r-l$. Each is at least $s$. Subtracting $p+1$ from either makes it strictly less than $j-s\le s-3$, by $2R+s+3\le p$. At $r<l$ the two ranges after shifting lie respectively in $[s,j-1]$ and $[0,j-1-s]$, again avoiding the three positions. Thus the period-three argument makes every coefficient of the relation zero. Evaluating at the three omitted cube roots deletes all the multipliers. The phases are the same for low columns by [the cycle calculation](homogeneous.md#parity-at-either-end). This extends (193) to every odd $j=-1,1,\ldots,2s-3$.

For clarity, at possibly negative order $a$ use the notation
$$
 \Phi_a(Z)=B_a(w;u)/\big((Z-1)(1-Z)^a\big),\qquad Z=(u-w')/(u-w).
$$
For $a<0$ take the rational expression $B_a(x;u)=F_{-a}(x,u)$ of [(31)](primitive.md#the-polynomial-primitive). It has degree at most $-a-1$ in $u$. At every order in use,
$$
        \delta(-\delta)^a\Phi_a(1)
          =-w\sum_{k=1}^{p-1} (w')^k k^a .                                 \tag{232}
$$
To see this, use the polynomial
$$
        E_a(x)=-(1-x)^p \sum_{k=1}^{p-1}
                         \left(\frac{-x}{1-x}\right)^k k^a .
$$
The finite geometric sum gives $E_0=x-x^p$. Also $x(1-x)\partial_x E_a=E_{a+1}$. Thus for $a\ge0$ it is the coefficient at $u^{-1-a}$ in the expansion at infinity of (23). For $a<0$ it is the coefficient at $u^{-1-a}$ in $F_{-a}$ by (31), including $E_{-1}=\ell$. Indeed both primitives have zero constant term and degree below $p$. For $E_a$ with $a<0$ in range the coefficient of degree $p$ vanishes by $\sum_{k=1}^{p-1}k^a=0$. At $x=w$ we have $-w/w'=w'$ and $(1-w)^p=w$. Taking the leading coefficient after the change of variables proves (232).

Multiplying the extended (193) by $\delta(-\delta)^{-j}$ gives $\sum_k(w')^k Q(k)k^{-j}=0$ in the stated range. The interpolant is odd because $U(p-k)=-U(k)$. For odd $j$, its coefficient at $j\bmod(p-1)$ is $-\sum_k U(k)k^{-j}$, twice the negative of the sum just shown to vanish. This proves (231).

## Checks

Run `python rotated_poles.py` with python-flint and assertions enabled. The [script](rotated_poles.py) interpolates the original binomial sums for 933 values at omitted parameters, including 453 at negative orders, at nine primes from 11 to 113. It checks 1,979 individual cancellations in the principal parts and counts 166,375 distinct frequencies over the 55 hexagons tested. [RotatedPoles.lean](RotatedPoles.lean) checks the determinant column operation and specialization, the residue and frequency reductions, the support windows, pole budgets, hexagon arithmetic and numerical bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/RotatedPoles.lean` from `notes/uniform-fermat/lean`. The arithmetic inputs, rational functions, series, translation to a determinant and application to orbits remain manuscript arguments.
