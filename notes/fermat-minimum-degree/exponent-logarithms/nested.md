# Standard disks by finite differences and nested matrices

**Computer-assisted proof draft.** For each $p\equiv5\bmod6$ tested below, a rational effective divisor of degree at most $p-6$ specializing to the five standard points is supported on the five points already in characteristic zero. Assume the [three leading equations](poles.md) on all arguments for the first nonzero logarithm digit. This input holds in the proof drafts at regular primes and by the [depth checks](arithmetic.md#the-depth-bound-at-all-quotient-parameters) for all 197 irregular primes between 1000 and 5000. The arithmetic arguments and the calculation require independent review.

The key is to remove **an entire cusp including every correction**, with one sequence of row operations. The remaining systems for all possible sizes of this cusp are nested. One elimination for each sign of a reflection checks them all.

## Coefficient equations

Write $g=(p-1)/2$. Let the cusp counts be $A\ge B\ge C$, and write $h$ for the common count at each sixth root. Then
$$
                      A+B+C+2h\le p-6,\qquad h\le g-3.
$$
We test the equations for $t=-1,0,1$ in the variable $Z=(u-w')/(u-w)$ as in [the sixth-root calculation](obstruction.md#changing-the-parameter). After the common row normalization there, the two sixth-root columns at index $0\le s<h$ are
$$
       Z^s\Phi_{s+t}(Z),\qquad
       (-1)^{1+t} Z^{-1-t-s}\Phi_{s+t}(1/Z),
$$
with $\Phi_{-1}=0$. All monomials $Z^k$ in $\Phi_e$ have $k\equiv e\bmod3$. Express each sixth-root column using representatives $0,\ldots,p$ modulo $p+1$, and denote the sum of these columns with their coefficients by $F_t$. The cusp sums are $C_{\xi,t}$ at $\xi^3=1$ from [formula (73)](mixed.md#the-normalized-cusp-columns). The index-$a$ column up to a nonzero scalar independent of $t$ is
$$
             \xi^{1+t}(-a)^t P_a(T)/(1-T)^{a+t},\qquad T=Z/\xi,\quad
             \deg P_a\le a-1,
$$
with $P_a$ the reciprocal polynomial in that formula. The largest cusp can be put at $\xi=1$.

The only possible corrections are at the largest cusp, when $A>g$. With this choice of coordinates the vanishing-coordinate index is $c=a$ in the last column of (22), with the next index congruent to $-cu$. Thus by [(2) and (3)](README.md#at-a-cusp) a correction multiplies the column by a scalar times $u^r$, with $a+r\le A$. This is a polynomial of degree at most $r$ in $1/(1-Z)$, since $u=(wZ-w')/(Z-1)$. In particular all the terms at $\xi=1$ have pole order at most $A+t$, with growth at infinity at most $Z^{-1-t}$. If the first cusp has a correction, an ordinary term at the largest index reaching valuation one is compulsory and has strictly higher pole order than all its corrections.

For each $3\le i\le p$ we have
$$
  [Z^i](1-Z^3)
    \left(F_t-\sum_{\xi^3=1}\frac{Z/\xi}{1-Z/\xi}C_{\xi,t}\right)=0.          \tag{105}
$$
Indeed the following expression is a polynomial of degree at most $p$:
$$
      F_t+\sum_{\xi^3=1}\left(1-\frac{1-Z^{p+1}}{1-Z/\xi}\right)C_{\xi,t}.
$$
At $Z=\xi$ the parenthesis has a zero of order at least $p-1$ by Frobenius. This suffices since $A+1\le p-5$. At the allowed $(p+1)$st roots of unity the polynomial is zero. So it is a multiple of $(Z^{p+1}-1)/(Z^3-1)$ with quotient of degree at most two. After multiplication by $1-Z^3$ this gives (105), since the terms beginning with $Z^{p+1}$ can be dropped. Conversely the differences of coefficients at separation three determine the evaluations at all allowed arguments, because a list of period three evaluates to zero there.

## Ordinary case

When $A\le g$, allow $g$ columns at **each** cusp and $g-3$ at each sixth root. There are no corrections. In (105) use three groups of rows according to the residue
$$
                                v=1+t-i\bmod3 .
$$
In each group a cusp column at $\xi$ is the same column as at $1$ times $\xi^v$. Thus it suffices to use one unknown per cusp order in each group, the three combinations being invertible by the Vandermonde determinant. The common minus sign on cusp columns is immaterial. The direct sixth-root column at $s$ occurs only in group $1-2s$, the reflected one only in $1+2s-p$. Indeed the reflected exponents before multiplication by $1-Z^3$ are $p-t-s-k$ for $k\equiv s+t\bmod3$. They are in the given representative range, as are $s+k$ on the direct side, whenever the entry is nonzero. Each group has $p-2$ rows since the three values of $t$ represent the three residues. Full column rank in each group kills every digit.

## Eliminating a large cusp

Suppose $A>g$, and put $K=p-A$, so $6\le K\le g$. In (105) fix $t$ and set
$$
           i_0=4\ \text{if }t=-1,\quad i_0=3\ \text{otherwise}.
$$
For $1\le k\le K$ put $l=p-k+t$. If $l\le p-3-|t|$, take the $l$th forward difference of the left sides starting at $i_0$. In other words multiply the series in (105) by $(1-Z)^l$ and extract index $l+i_0$. Only available indices are used.

The contribution from $\xi=1$ vanishes. In fact it comes from
$$
             (1-Z)^l Z(1+Z+Z^2)C_{1,t}.
$$
This is polynomial since $l\ge A+t$ and has degree at most $l+2-t<l+i_0$ by the growth at infinity. This argument allows all the correction terms, with no need to compute their coefficients or to bound the number of them.

For the remaining four centers use the involution sending the original normalized function $f(Z)$ to $(-Z)^{-1-t} f(1/Z)$. It preserves vanishing on the allowed arguments, exchanges the two sixth-root columns and takes the index-$a$ cusp column at $\xi$ to $(-1)^{a-1}$ times the one at $\xi^{-1}$. The last claim follows from the reciprocal polynomial expression and $\xi^3=1$. For the discarded cusp it preserves the two pole and growth bounds used above. Apply the sum and difference with this involution **before** taking (105). For sign $\varepsilon=\pm1$ the two sixth-root columns combine with relative coefficient $\varepsilon$. The two remaining cusp columns combine with relative coefficient $\eta=\varepsilon(-1)^{a-1}$. In position $i$ of (105) this amounts to multiplying the column at $1$ by
$$
         \xi^{1+t-i}+\eta \xi^{-(1+t-i)}
$$
for a primitive cube root $\xi$. For the three residues use $(2,-1,-1)$ when $\eta=1$ and $(0,1,-1)$ when $\eta=-1$, dividing out $\xi-\xi^{-1}$ in the latter case. Both signs together detect all original coefficients. There is no assumption that the original cusp counts agree. Each of these two cusp orders is bounded by $K-6$ after taking the combinations.

## Nested rank tests

For each sign make one ordered matrix, using all $k$ through $g$. The following are the row levels and column costs.

- At level $k$ keep only $(-1)^{k+1}=\varepsilon$, and take the available differences for the three $t$ above. Discarding the other rows only weakens the test.
- At cost $a+6$ include the combined cusp column of order $a\ge1$. At cost $2s+8$ include the combined sixth-root column at index $s\ge0$. Stop at cost $g$.

For the actual $K$, every remaining unknown occurs by cost $K$, and every row of level at most $K$ is valid. We need full column rank in each of these restrictions. In increasing cost order reduce each column by the earlier pivots, always using its first remaining nonzero entry. Require the new pivot to occur at level at most the cost. Keep all later entries of the reduced column. Thus every reduction uses only earlier columns and is unchanged in the indicated prefix up to its pivot. The reduced columns of any prefix have distinct first nonzero positions within the prefix and are independent. This proves the assertion at every $K$ simultaneously.

It follows that all coefficients outside the large cusp are zero. Use the original row $t=0$ there. The sum at the cusp now has total pole order at most $A<p-2$ and vanishes at $p-2$ arguments, so it vanishes identically. The compulsory leading pole rules out corrections, and the distinct orders of the ordinary columns kill all the remaining digits. In both cases the [first nonzero digit construction](README.md#at-a-sixth-root-point) now gives a contradiction unless the divisor is supported on the centers.

## Computation

[The implementation](nested.cpp) computes $\Phi_e$ by (71) with $G(V)=V^2 A(V^3)$, $G'(V)=V B(V^3)$ from $3G''=1-(G')^3$. For a cusp at $1$ it uses $Z(1+Z+Z^2)P_a/(1-Z)^{a+1}$ for $t=1$ before scalar multiplication, then multiplies twice by $1-Z$ to get the other two columns. Only degrees through $p-1$ of the denominator expansion are needed. For the high differences convolve the list beginning at $i_0$, divided termwise by factorials, with $(-1)^r/r!$ and multiply the output at $l$ by $l!$.

All operations are exact. In products using GMP every coefficient in the product before reduction is bounded by $(p+3)p^2<2^{64}$. The short multiplication uses $12p^2<2^{32}$ for the allowed $p\le10000$. The echelon step adds at most $(p-1)^2$ per pivot to entries reduced at intervals of $\lfloor(2^{32}-p-1)/p^2\rfloor$ steps. The remaining convolutions use signed 64-bit sums.

Use a C++17 compiler with 64-bit GMP and assertions enabled, and python-flint for [the checks](nested.py).

```sh
c++ -O3 -std=c++17 nested.cpp -lgmp -o /tmp/fermat-nested
python nested.py compare /tmp/fermat-nested
python nested.py /tmp/fermat-nested 29 3000 > /tmp/fermat-ranks.txt
python nested.py audit /tmp/fermat-ranks.txt 3000
```

The direct comparison reconstructs every uncorrected column from (105) at each allowed argument and checks against the original binomial sums in the geometric power basis (24), allowing a single nonzero scalar per column. It compares 458,127 entries over the eleven nonsplit primes from 29 through 113. The [Lean file](Nested.lean) checks the two residue groups for the sixth-root columns, the two-sign implication, the degree bound for the differences and independence for every prefix given the pivot properties. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Nested.lean` from `notes/uniform-fermat/lean`. The arithmetic, transformations and actual ranks are outside Lean.

## Results

For every prime $29\le p<3000$ with $p\equiv5\bmod6$, the three ordinary matrices have full column rank, and the pivot condition holds for both signs. The [217 records](nested.txt) give $p$, three ordinary ranks in order $0,1,2$ and, for each of the signs $+,-$, the number of columns checked and the minimum difference between column cost and pivot level. This covers 307,476 prefix tests. The full computation of a record includes each individual pivot check. The audit alone checks prime coverage and the totals in each record.

At the **135 primes** in this set above 1000, combine this calculation with [the orbit and depth tests](arithmetic.md). A non-torsion point of degree below $p-5$ would have only standard reductions and then be supported on the centers already, which is impossible. The distinguished line gives the matching upper bound. With the [earlier proof drafts](thousand.md) and the [split cases](arithmetic.md), this gives the predicted minimum at **every prime from 11 through 2999**. This is a finite calculation. Neither full rank of these systems nor the global arithmetic hypotheses have been proved for unbounded primes.
