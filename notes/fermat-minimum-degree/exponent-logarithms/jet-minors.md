# Higher logarithm equations and a test on the whole line

**Computer-assisted research draft.** For every regular prime $41\le p<10000$, the rational logarithm digits of [the plane calculation](plane.md) meet the space of jets of order at most **seven** along the entire reduction line only at zero. This excludes a space of dimension $8(p-2)-28=8p-44$. The criterion below also works outside the computed range. It uses a determinant of size three and three scalar coefficients. This is a constraint on digits and leaves the all-primes minimum problem open. The local and global comparisons and the computation require independent review.

## Calibrating the equations through weight fourteen

Use $p\ge41$ regular. Write $Z_n=W_{1-n}$ and use $b_i,d_i$ of [(33)](primitive.md#a-diagonal-identity), viewed as forms of degrees $i$ by homogenizing the section $(x,y)=(u,1-u)$. Thus
$$
 b_i=\frac{\beta_i}i\big((x+y)^i-x^i-y^i\big),\quad
 \beta_i=-B_{p-i}/i,\qquad d_r=[T^r]\exp\left(\sum_{i\ge3,\ i\ {\rm odd}} b_iT^i\right).
$$
Write $J=xy(x+y)$ and $S=x^2+xy+y^2$. In particular $b_3=\beta_3 J$, $b_5=\beta_5 JS$, $b_7=\beta_7 JS^2$ and $b_9=\beta_9 J(S^3+J^2/3)$.

Assume availability of the global symbol combinations in [the derivative comparison](derivative.md#statement) through weight fourteen, with constants $C$ from (37). We verify this in the test below. For even $6\le n\le14$ we claim
$$
                   Z_n=\sum_{3\le i\le n-3,\ i\ {\rm odd}} U_{n,i} Z_i       \tag{153}
$$
at **every** quotient parameter. The coefficients are common to all the digits. Write
$$
 \begin{aligned}
 U_{n,i}&=b_{n-i}C(n-i-1,i-1)
                +\mathbf1_{(n,i)=(14,5)}\,\rho b_3^3 && (i\ge5),\\
 U_{n,3}&=\left(d_n-\sum_{5\le i\le n-3,\ i\ {\rm odd}} U_{n,i}d_i\right)/d_3 .
 \end{aligned}
$$
Here $\rho$ is a scalar to be determined. Each coefficient is a symmetric form of degree $n-i$ on the sum-zero plane, divisible by $J$. In fact $d_3$ is a unit times $J$ and every term in the numerator is divisible by $J^2$. In addition $U_{n,3}\equiv b_{n-3} C(n-4,2)\pmod{J^3}$ by $C(a,b)+C(b,a)=1$ and the degree-two products in $d_n$.

### A common correction

Use the [all-parameter input at $k=2$](shifted.md#the-input-for-the-cochains) through $N=14\le (p-1)/2-3$. Work simultaneously with all quotients and a basis of digits using common local functionals, extending by linearity. Subtract the torsion input $d_i$ multiplied by $Z_3/d_3$ from each input and the corresponding cochain. By [(39)–(41)](derivative.md#two-input-series-and-the-grading) both formulas remain valid. In this subsection use $Z_i,f_i$ for the resulting inputs and cochains, so $Z_3=Z_4=0$.

The scalar series $h_u$ of (41) equals one through degree five and has zero coefficient in degree seven by [the torsion calculation](line-jets.md#two-annihilators). Its coefficient in degree six is a constant times $b_3^2$, and in degree nine a constant times $b_3^3$. Indeed apply (41) to the torsion cochain at nine and twelve. At nine the single term $b_9$ cancels and the only possible triple is $(3,3,3)$. Divide by $d_3=b_3$. At twelve the double products cancel by (42), leaving only the quadruple $(3,3,3,3)$ and terms using the degree-six coefficient already determined. A possible degree-eight coefficient multiplies $d_4=0$.

The cochains through degree four vanish by the character argument in [the interpolation proof](derivative.md#interpolation-of-the-actual-global-cochains). Thus $f_6=0$ and $Z_6=0$. For $i=5,7,9$ the additivity error in (39) vanishes in order, since the only positive action weights below five are at three, and at weight four the action vanishes. Formula (41) and the character argument give $f_i=Z_i\chi_{i-1}$. For even $n$ through twelve the error of additivity of $f_n$ is therefore exactly
$$
           -\sum_{i\ge5,\ i\ {\rm odd}} b_{n-i} Z_i\,\chi_{n-i-1}\otimes\chi_{i-1}
$$
with $i\le n-3$. The double action of weight six at $n=12$ meets $f_6=0$. Locally (41) gives $Z_n+\sum_i e_{n-i,i} b_{n-i} Z_i$ at $\tau_n$, since the possible term of offset six meets zero as well. The [central extension and local comparison](derivative.md#the-last-comparison) now give (153) on these subtracted inputs through twelve. The argument needs just the displayed additivity error, the equivariance and the local values there. In particular
$$
                              Z_8=b_3 C(2,4)Z_5.
$$

We explain why only one additional scalar is needed at fourteen.

* The entire cochain $f_8$ is a fixed cochain times $b_3 Z_5$. Indeed every linear combination killing that coefficient has additive error zero, so it is an additive character of even weight eight and is zero by regularity.
* The cochain $f_{11}-Z_{11}\chi_{10}$ is a fixed cochain times $b_3^2 Z_5$. The only possibly nonzero terms of its additivity error come from action weight three on $f_8$ and the double action of weight six on $f_5$. Locally the discrepancy at $\tau_{11}$ is a constant times $b_3^2 Z_5$ by (41), the description of $h_u$ and the formula for $Z_8$. Thus any linear combination killing $b_3^2 Z_5$ is an additive character killed at $\tau_{11}$, hence is zero.
* At fourteen the additivity error is the same tensor sum as above through $i=11$, plus a fixed error times $b_3^3 Z_5$. The extra terms come only from the discrepancy at eleven, weight six acting on $f_8$ and the triple action on $f_5$. The double action of weight eight meets $f_6=0$. In (41) the offsets of the potentially surviving terms on $Z_i$ are $0,3,5,6,7,9$. At six the multiplier is proportional to $b_3^2$ and at nine it is a constant times $b_9$ plus a constant times $b_3^3$. The former constant is $e_{9,5}$. Thus the extra local value is again a fixed scalar times $b_3^3 Z_5$.

Apply the central extension comparison to every linear combination killing $b_3^3 Z_5$. This gives the desired formula without the extra term on these combinations. By linear algebra the discrepancy is therefore a common scalar $\rho$ times $b_3^3 Z_5$ on the full set. Restoring the subtracted torsion input gives the formula for $U_{n,3}$ in (153).

### Determining the scalar

Include the rational sixth-root divisor $G$ at the wild quotients. This is allowed by the [integral logarithm calculation](residue-test.md#passing-from-residue-classes-to-the-logarithm-digit), applying the digit test to $p$ times its class on the cyclic quotient. After the torsion subtraction it gives $R_n(G;u)$ by [(32)–(34)](primitive.md#removal-of-the-poles). By (36), $R_5(G;u)$ is nonzero away from the three roots of $\Delta$. Hence one can calculate $\rho$ by
$$
 \rho=\frac{R_{14}(G;u)-\sum_{i=5,7,9,11} b_{14-i} C(13-i,i-1)R_i(G;u)}
                 {b_3^3 R_5(G;u)} .                                        \tag{154}
$$
At most $(p-3)/2$ arguments are double roots of $\ell$, and at most five others are excluded by $\Delta S$. Therefore two eligible wild arguments exist. The program uses both and requires agreement. To evaluate $P_n(G;u)$ in (34) use the binomial sums of (31), weighting each term indexed by $a,b$ by
$$
 \sum_{w^2-w+1=0}\frac{w^{a-b}}{u-w^p}
 =\frac{u T_{a-b}-T_{a-b-p}}{S(u,1-u)},\qquad
 T_i=(2,1,-1,-2,-1,1)_{i\bmod 6}.
$$

## From a determinant to separation

Use the notation of [the change of variables](line-jets.md#the-change-of-variables). Write $E_i=T_{D-i}$ for $D=p-3$. For order at most $s$ we have $E_i=0$ for $i>s$ as well as for $i=-1,0,1,3$. By (148), (153) gives
$$
                 E_j=\sum_{2\le i\le j-3,\ i\ {\rm even}}
                         U_{j+1,i+1}(\partial) E_i                           \tag{155}
$$
for odd $5\le j\le13$. In the following construction one can also use any longer family of homogeneous equations with coefficients divisible by $J$.

Let $k=\lfloor s/2\rfloor$. Choose $k$ distinct odd indices $j>s$ from (155) and take the $k$ columns $i=2,4,\ldots,2k$. Form the homogeneous polynomial
$$
                 Q=J\det\big(U_{j+1,i+1}/J\big)_{j,i},                       \tag{156}
$$
with absent entries zero. By the adjugate identity
$$
                              Q(\partial)E_i=0
$$
for every column. In fact the divided matrix acts on the vector of $J(\partial)E_i$, as the differential operators commute. This keeps just one copy of $J$ outside the determinant. The same conclusion holds for odd layers by (155). One can view these forms as a module over the commutative ring of differential operators with both variables truncated at exponent $p$. The ring itself gives this module on the rectangle of exponents below $p$, by acting on $X^{p-1}Y^{p-1}$.

Suppose $Q\ne0$ of degree at most $D-s$, with only simple roots at the three cusp directions and every other root of multiplicity $m_\alpha\le2$. Assume $2s+5\le p$. A sufficient condition for exclusion of all digits of order at most $s$ is
$$
                 3(s+2)+\sum_{\alpha\ {\rm noncusp}}
                             (2s+2+m_\alpha)\ \le\ p-1.                      \tag{157}
$$
Here a root $\alpha=(a:b)$ refers to the direction of $M=ax+by$.

Indeed take the [binary form decomposition](line-jets.md#separating-the-five-directions) for each $E_i$ separately and put $n=D+1$. At a cusp the input is a scalar times $M^{n-i-1}$, whose contribution to (147) is divisible by precisely that power of $M$ if the scalar is nonzero. These exponents distinguish the layers. At a noncusp take $k'=i+1$, $t=n-k'$ and another independent linear form $N$. The possible monomials are $M^{t-h} N^h$, $0\le h<m_\alpha$. In the chart top (147) the largest loss in exponent from $n$ is $2k'+h$. In fact after division by $M^{t-h-k'}$, restriction to $M=0$ gives
$$
                 \binom{t-h}{k'}\left(-\frac{ax^2+by^2}2\right)^{k'} N^h ,
$$
which is nonzero there. This uses $k'\le t-h<p$, and the latter bound on $k'$ follows from $2s+5\le p$. The losses are all distinct since $h\le1$. By (157) the output spaces for distinct directions are independent in degree $n$, so the extremal loss in each direction forces its coefficient to vanish. Repeating proves all the $E_i$ vanish, and (146) then gives $z=0$.

### Low orders

The following tests result by taking the first $k$ odd indices greater than $s$. In each case $Q$ is $J$ times the polynomial in the second column. The coefficients are computed by (153) and (156).

| $s$ | $Q/J$ | Sufficient condition | Prime bound |
|---|---|---|---:|
| 5 | $\delta S^2$ | $\delta\ne0$ | $p\ge53$ |
| 6 | $aS^3+bJ^2$ | $ab\ne0$ | $p\ge127$ |
| 7 | $tS^6+uS^3 J^2+vJ^4$ | $tv(u^2-4tv)\ne0$ | $p\ge233$ |

For example
$$
 2\delta=\beta_5^2 C(4,2)-2\beta_3\beta_7 C(2,4)C(6,2).
$$
The shapes follow from the symmetric weights $4,6,12$ after division. Each factor $S^3-cJ^2$ with $c\ne0$ gives six distinct noncuspidal directions, except that at $c=27/4$ the three directions are double. To see this, on $y=1$ take the logarithmic derivative of $S^3/J^2$. Off $SJ=0$ its zeros are precisely $1,-2,-1/2$, all simple and all above $27/4$. With double directions the total cost in (157) only decreases. For five use the two double directions from $S^2$.

## Computation and replay

The [two operators](two-operators.md) supply the required exterior combinations for $n=8,10,12,14$ throughout the tested range by full column rank, using the two real $p$-unit boundaries there. The diagonal cases require no symbols. For clarity, given $x_i$ in (130) at $\lambda=1$, take $l=i+1$ and $r=n-l$. Then
$$
          x_i=\beta_l\beta_r(n C(r-1,l-1)-r).
$$
This follows by [(48)](moments.md#the-matrix-in-the-moment-coordinates) using $A_l=\beta_l Y_l$ and $E_{nl}=B_{p-r}$, or by direct comparison with (96). Complete the entries by $C(a,b)+C(b,a)=1$. At $p\ge47$ we independently compare $C(2,4),C(2,6)$ with [the first two calibrated constants](cauchy.md#calibrating-two-rows).

At the 721 regular primes from 41 through 9973, the fifth minor is always nonzero. The sixth condition on $a,b$ fails at 47, 397 and 701. The seventh condition on $t,u,v$ fails at 277 and 701. For the order-seven claim use only the last test. It succeeds by separation at **688** primes. There are 31 regular primes in the range below 233. At these and the two failures the following direct calculation gives rank 45 at all **33** primes.

The polynomial $Q$ for order seven is still nonzero of degree fifteen in these cases. For $i=2,4,6$ write $E_i$ in the basis $X^aY^{D-i-a}/(a!(D-i-a)!)$. Let $q_l=[x^l]Q(x,1)$, $m=\deg Q(x,1)$. The conditions on its coefficient list $(w_a)$ are
$$
                 \sum_{l=0}^{m}q_l w_{a+l}=0,\qquad 0\le a\le D-i-15.
$$
Use the first $m$ and last $15-m$ entries freely, solving in order with $q_m\ne0$. Thus there are $45$ columns over the three layers. Recover $E_5,E_7$ by (155). Require the three original equations (155) at $9,11,13$ and the chart top (147). This is the matrix whose full column rank suffices even with colliding directions.

Run the following commands with python-flint, C++17 and assertions enabled.

```sh
c++ -std=c++17 -O3 cup.cpp -o /tmp/fermat-jet-symbols
python jet_minors.py /tmp/fermat-jet-symbols 10000
```

The [script](jet_minors.py) uses the prime bound exclusively. [JetMinors.lean](JetMinors.lean) checks the adjugate argument, scalar calibration given the vanishing on combinations, the ninth action polynomial, the determinant expansion at order six, the critical factorization, distinct losses and numerical bounds. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/JetMinors.lean` from `notes/uniform-fermat/lean`. The calibration of actual cochains, arithmetic inputs, matrix calculation and chart argument remain outside Lean.
