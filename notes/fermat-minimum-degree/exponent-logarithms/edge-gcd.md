# A common integer test for the two sixth roots

**Computer-assisted research draft.** Let $p\ge11$ be regular. On $X^p+Y^p+Z^p=0$ call the three rational cusps and the two points $(w,1-w,-1)$ with $w^2-w+1=0$ standard. Assume $d\le p-2$.

* Suppose all reductions of a rational effective divisor of degree $d$ are standard. Write $A\ge B\ge C$ for the three cusp counts and $h$ for the multiplicity at each sixth root. If
$$
                 A+B\le63,\qquad (p\le48005\ \text{or}\ h\le16001),             \tag{176}
$$
  the divisor is supported on the actual standard points. Both size restrictions can be dropped for $p\equiv1\bmod6$.
* Suppose $K$ is a degree-$d$ number field with **one place above $p$**. Every $K$-point is standard if $p\le48005$ or $d\le32003$. There is no assumption on the residue degree or on generation of $K$ by the coordinates.

The arithmetic, series and finite calculation arguments require independent review. The second claim is a restriction on the local behavior of low-degree fields. The general minimum is still open.

## A necessary common divisor

In the nonsplit case $p\equiv5\bmod6$ consider the four rows $t=-3,-1,0,1$ of the [binomial moment system](bernoulli.md), with only the two sixth-root clusters of length $h$ each. We show that these columns have full rank for $p\le48005$ or $h\le16001$. The linear algebra here does not use regularity. We use the series and notation of [(70)–(72)](obstruction.md). Now $2h\le p-3$ by parity, so $2(s+t)<p$ for every column $0\le s<h$. The top coefficients in (71) remain units.

First check the [argument removing the excluded parameters](obstruction.md#removing-the-excluded-parameters) at this larger length. In row $t=-1$ the reflected columns start at power at least $p-2(h-1)+2\ge7$. In powers zero through five the only possible entries are the single contributions of columns $1,2,3$ at powers $1,3,5$ respectively. Each is nonzero if present. The period-three condition kills all three. In row $t=0$ the reflected columns start at power at least five and we compare powers zero and three to kill column zero. Reflection gives the same on the other side. After these steps all remaining columns have $s\ge4$. In every row the direct powers are between five and $p-4$, and the reflected powers after adding $p+1$ are at least three and at most $p$. Periodicity therefore forces every coefficient to vanish.

Suppose some column coefficient survives. Choose the **least** index $s$ across both sides with a nonzero coefficient, putting that side first. In its residue class modulo three there must be a matching reflected block by the [highest power argument](obstruction.md#the-two-edges). Take the largest occupied index $S$ in that block, so $S\ge s$. Put
$$
 k_t=1+((s+t-1)\bmod3),\qquad n_t=s+t+k_t .
$$
The first possible power on the direct side is $s+k_t$. The first actual reflected power is $p-2S-2t$. The row $t=1$ thus gives
$$
                     3s+3\le 2S+s+k_1+2\le p.                             \tag{177}
$$
In particular $s\le16000$ under either proposed bound. For every $t\in\{-3,-1,0\}$ with $k_t+2t<k_1+2$, just column $s$ can contribute at $s+k_t$ in this block, so
$$
                     [V^{n_t}]G(V)^{k_t}=0\pmod p.                         \tag{178}
$$
This always includes $-3,-1$ and includes zero when $3\nmid s$.

## Computing over the integers

Set $E(X)=G(3X)/3$ and $z=E'(X)$ in characteristic zero. Then $z'=1-z^3$. Define $P_{n,j}$ by differentiating $\exp(T E(X))$ $n$ times, dividing by that exponential and extracting the coefficient of $T^j$. This gives integer polynomials in $z$ by
$$
 P_{0,j}=\mathbf1_{j=0},\qquad
 P_{n+1,j}=(1-z^3)\partial_zP_{n,j}+zP_{n,j-1},
 \qquad P_{n,-1}=0 .                                                         \tag{179}
$$
Evaluation at $X=0$ gives
$$
      P_{n,j}(0)=\frac{3^{n-j}n!}{j!}[V^n]G(V)^j .
$$
All factors are units modulo the candidate $p$ when $n=n_t$ and $j=k_t$ by (177). Indeed $n_t\le s+3$. The differential recurrence for $G$ uses only units to this order as well.

The [integer program](edge_gcd.cpp) uses $j\le3$ and $N=16004$. In $P_{n,j}$ only powers $r\equiv2j-n\bmod3$ with $r\le2n-j$ are possible, by induction. Powers $r>N-n$ can be discarded since the exponent drops by at most one at each step. For every $s=4,\ldots,16000$ the program takes the gcd of the integers required to vanish by (178). It removes all factors supported on $(s+2)!$, repeatedly taking gcds until coprime. No candidate $p$ is removed by (177).

Of the 15,997 gcds, all reduce to one except at $s=81$, where the remainder is 137. But (177) would require $p\ge246$ there. This proves the claimed full rank. As a separate check [the Python program](edge_gcd.py) matches all 16,004 recorded entries against the inverse series from [the original calculation](obstruction.py), modulo 65,537. This checks the recurrence in one characteristic. The gcds themselves use exact integers.

## Allowing cusps

Take $p>10000$ nonsplit and $1\le A+B\le63$. Let $m$ be $A+B$ rounded up to an odd integer, and $b=\lfloor m/2\rfloor$. Then $A\le m\le63$, $C\le B\le b$ and $2h+m\le p-2$ since the upper bound is odd. All cusp columns are ordinary in this range. Apply the [normalized cusp calculation](mixed.md#the-normalized-cusp-columns). For the four rows use (74) in the ranges
$$
 \begin{array}{ll}
  3\le j\le m+3-2t & (t=-1,0,1),\\
  6\le j\le m+3-2t & (t=-3).
 \end{array}                                                                \tag{180}
$$
In that formula take $\Phi_e=0$ for $e<0$. Here are details justifying the extra row and the cutoffs.

* The cusp substitution (73) still holds for $t=-3$. At infinity its growth is now at most quadratic. Each pole has order at most $m+1<p-2$. In the decomposition of $H_t$ the argument for simple poles is unchanged. Subtracting the terms $C_{\xi,t}/(1-Z/\xi)$ may now leave a polynomial of degree at most one in addition to the simple fractions.
* When $s+t<0$ the two normalized sixth-root terms have degree at most two. Indeed for $t=-3$ use the [polynomial primitive](primitive.md#the-polynomial-primitive) of degree at most $2-s$ in $u$, the linear factor to power $s$ in (24), and the normalization by a scalar times $(1-Z)^2$ multiplying the result. For $t=-1$ the only such column vanishes. These terms can be included in the numerator of $H_t$. Multiplying by $1-Z^3$ puts both the low terms and the polynomial and simple-fraction errors strictly below the ranges in (180).
* When $s+t\ge0$, the direct powers are at most $p-4$, and reflected powers are negative before wrapping. After wrapping the reflected powers start at $p-2(h-1)-2t\ge m+4-2t$. Thus $H_t$ is proper and no reflected powers enter (180). Direct columns through $s=m+8$ suffice since all larger indices have first power at least $m+10$. The constant term of $\Phi_0$ is included, also at $s=3,t=-3$.

Use the [three modes](mixed.md#reduction-to-integer-matrices) on these ranges for each odd $m=1,3,\ldots,63$. The denominator in the cusp expansion is $(1-T)^{a+t+1}$, interpreted directly as a polynomial multiplier for nonpositive exponent. The calculation needs graph coefficients through degree at most $m+10<p$. Group rows by $1+t-j\bmod3$. Use three independent modes per cusp order through $b$ and a single variable for each order $b+1,\ldots,m$. Indeed above $b$ only the largest cusp occurs, so we can divide each block by its mode scalar and rescale the lower independent variables. This even allows $m$ orders at that largest cusp, independently of how many orders occur at the others. Each direct sixth-root column is supported in a single group by (71), so it too can absorb the rescaling.

The [matrix constructor](mixed.py) clears column denominators supported below $p$. The [minor calculation](mixed_minors.py) discards a few equations. In descending order of direct sixth-root index, if a column has just one nonzero entry on the remaining rows, delete that row. Drop only sixth-root columns that have become zero. This gives a necessary system still containing every cusp unknown. For each $m$ take square minors using every column, with the rows chosen using pivots modulo 65,537 after shuffling. The recorded run used 77 minors in the 32 cases, with at most seven per case. For each case the gcd of their **integer** determinants is positive with no prime divisor above 500. Thus full column rank holds at every candidate prime. The row selection has no bearing on the validity of the certificate. This kills every cusp coefficient by mode inversion, leaving just the pure pair case. A slower calculation using two row Hermite reductions also confirmed cusp elimination through $m=57$.

## Deducing the field statement

For a divisor with only standard reductions, work one closed point at a time. Rational cusps require no comparison. For a noncuspidal point the two sixth-root counts agree by [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md). Passing to a component can only decrease $h$ and the maximum sum of two cusp counts. Compare with the rational divisor supported on the standard centers with the prescribed reduction. In the split case, or if $h\le1$, use the [uniqueness lemma](rigidity.md#uniqueness-lemma), noting that a cusp reduction must occur if the degree is $p-2$. For $p<10000$ use the [finite classification](ten-thousand.md) and [nonstandard reductions of the residual section](lifted.md#why-reduction-modulo-p-suffices-for-the-degree). In the other cases the [first differing level](rigidity.md#the-first-differing-digit) gives a nonzero vector on the indicated columns. It satisfies the four equations by the [fourth moment argument](fourth-lift.md#a-comparison-in-terms-of-the-reductions). The preceding calculation excludes it.

Now take the rational divisor from all embeddings of $K$, including multiplicities if the point is defined over a proper subfield. A single place above $p$ gives a single Frobenius orbit of reductions. Each joint permutation and Frobenius orbit of nonstandard reductions has at least two Frobenius cycles by [the local degree argument](local-degrees.md#the-sets-of-places), independently of (175). Thus by symmetry either all reductions are at one cusp, handled by uniqueness, or all are on the pair. In the latter case $A+B=0$ and $2h=d$, giving (176) in the claimed range.

## A large index near the degree limit

Here is a consequence even for $p>48005$. Suppose $K=\mathbb Q(x,y)$ has just one place $v$ above the regular prime $p$ and $(x,y,-1)$ is a nonstandard point of degree
$$
                            p-16003<d\le p-2 .
$$
Then $p\equiv5\bmod6$, $d$ is even, $x,y$ are integral at $v$, and
$$
             p^{d/2-1}\ \bigm|\ [\mathcal O_{K_v}:\mathbb Z_p[x,y]].          \tag{181}
$$
In particular these coordinates cannot generate the local ring of integers. The index here is the index of the additive groups. We can assume $p>48005$ by the one-place result. The conclusions on the prime and integrality follow from the same proof, which leaves only reduction to the nonsplit pair. Write $d=ef$, with residue degree $f$ even and ramification index $e$. Let $w$ be the sixth root lifting the reduction of $x$, and put $z=x/w-1$.

First suppose $f=2$, so $h=e=d/2$. We show that $z$ has valuation at least two in the integer normalization at $v$. Take $Q(T)=\prod_{i=1}^h(1-z_iT)$ on the disk over $w$ as in [(108)](rigidity.md#the-first-differing-digit). Its coefficients are integral over the unramified quadratic base and every coefficient of positive degree has $p$-adic valuation at least one. In fact
$$
                  2l>p-16003\quad\Longrightarrow\quad
                       v_p([T^l]Q)\ge2.                                     \tag{182}
$$
This is immediate if the first differing level on both disks exceeds one. Otherwise let $R$ be the greatest occupied column index on either side at level one. By (108) and the triangular binomial change in (109), $R+1$ is the greatest degree of a coefficient of valuation one on the two disks. Use the block matched to $R$, taking $R$ on the reflected side. It has a least direct index $s$, necessarily at least 16001 by the common divisor calculation applied to the global minimum. The first-power comparison in the row $t=1$ gives
$$
            2R+s+k_1(s)+2\le p,\qquad s+k_1(s)+2\ge16005.
$$
The second inequality uses $k_1(16001)=3$ and $k_1(s)\ge1$ thereafter. Hence $2(R+1)\le p-16003$, proving (182).

If $z$ had valuation one in the integer normalization then $v_p(z)=1/e$. Every positive-degree term of $Q(1/z)$ has strictly positive valuation. For $2l\le p-16003$ use $l<e$, and for larger $l$ use (182) and $l\le e$. This contradicts $Q(1/z)=0$.

Finally work modulo $p$ in the local integers, now for arbitrary even $f$. There is a copy of $\mathbb F_{p^2}$ from the unramified quadratic base. Write $y=(1-w)(1+z')$. Both $z,z'$ lie in the maximal ideal. Since $2e\le d<p$, the terms $z^p/p,(z')^p/p$ vanish modulo $p$. Using $w^p+(1-w)^p=1$, the Fermat equation after division by $p$ gives
$$
          w^p L(z)+(1-w)^p L(z')=0,\qquad
          L(T)=\sum_{j=1}^{p-1}\frac1p\binom pj T^j
$$
in that ring. The polynomial $L$ has unit linear term and so is invertible under composition on the nilpotent ideal. Thus both coordinates belong modulo $p$ to the algebra $\mathbb F_{p^2}[z]$. Its dimension over $\mathbb F_p$ is at most $2\lceil e/2\rceil$ when $f=2$ by the valuation just proved, and at most $2e$ for $f\ge4$. Both are at most $d/2+1$. Since the ambient quotient has dimension $d$, the claimed index follows. The order has full rank because $x,y$ generate the field.

## Reproduction

Use GMP, python-flint and Python with assertions enabled. Include the GMP header and library search paths if needed.

```sh
c++ -O3 -Wall -Wextra -std=c++17 edge_gcd.cpp -lgmpxx -lgmp -o /tmp/fermat-edges-gcd
/tmp/fermat-edges-gcd 16000 65537 > /tmp/fermat-edges.txt
python edge_gcd.py /tmp/fermat-edges.txt
python mixed_minors.py
lean EdgeGcd.lean
```

[EdgeGcd.lean](EdgeGcd.lean) uses the Lean standard library. It verifies the exponent bounds, the offsets and index cutoff, the support and truncation inequalities in (179), the padding and ranges in (180), and the local index inequalities. It does not verify the arithmetic inputs, series or matrix identities, nor the output of the programs.
