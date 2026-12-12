# Direct binomial sums and three permutation tests

**Computer-assisted proof draft.** At the nonsplit primes in this calculation the [three equations (21)](poles.md#the-five-sets-of-columns) exclude every noncentral lift through degree $p-6$ of a divisor supported on the five standard points in reduction. Here $p\equiv5\bmod6$ and the equations must hold at every argument. The [orbit and depth tests](arithmetic.md) supply the arithmetic hypotheses for the applications above 1000. This method works on the binomial sums themselves. In particular it avoids the Laurent expansions and high differences of [the first computation](nested.md). The arithmetic and numerical argument requires independent review.

## The action on the columns

Write $g=(p-1)/2$ and use triples $a,b,c\ge1$ with $a+b+c=p$. Put $q=a+b$, $u=a/q$ in the prime field and
$$
 W_t(z;u)=\sum_{a/q=u}\binom qa q^t z_{abc},\qquad t=-1,0,1.
$$
For the ordinary case allow cusp counts up to $g$ each and $h=g-3$ terms at each sixth root. In the geometric power basis [(24)](poles.md#the-five-sets-of-columns) we use the following arrays, where $w^2-w+1=0$, $w'=1-w$, $\delta=w-w'$.
$$
\begin{aligned}
 X_j&=1_{a=j},\quad Y_j=(-1)^{p-b}1_{b=j},\quad Z_j=(-1)^{p-a}1_{c=j}
                                            &&(1\le j\le g),\\
 F_s&=w^a(w')^b(a+w'c)^s,\qquad F'_s=(w')^a w^b(a+wc)^s
                                            &&(0\le s<h).
\end{aligned}
$$
The third sign is the one in the cyclic chart at $c$. In fact $a+w'c=q(u-w')$. Work over the quadratic field, testing the linear map from **formal** column coefficients to all the $W_t$. The kernel is stable under the following two operations on the columns:
$$
                 R z_{abc}=(-1)^{a+c} z_{bca},\qquad
                 S z_{abc}=z_{bac}.
$$
Indeed in coordinates $(-1)^c z_{abc}$ these are ordinary permutations. By Wilson's theorem $W_t$ in these coordinates sums with weights $-q^{t+1}/(a!b!c!)$. Permuting the triple moves a fixed parameter to a fixed parameter and changes $q$ by a factor depending only on the parameter. The zero equations therefore persist.

On the cusp columns $R$ cycles $X_j,Y_j,Z_j$ in that order. The reflection $S$ exchanges the first two times $\sigma_j=(-1)^{j-1}$ and multiplies the third by $\sigma_j$. On the other columns
$$
 R F_s=(-w)^{s+1}F_s,\qquad R F'_s=(-w')^{s+1}F'_s,\qquad
 S F_s=(-1)^s F'_s,\qquad S F'_s=(-1)^s F_s .
$$
For the rotation use $b+w'a=-w(a+w'c)$ and
$(-1)^{a+c}w^{b-a}(w')^{c-b}=w^{2p}=-w$. Both $-w$ and $-w'$ have order three. These operations on the formal coefficients satisfy $R^3=S^2=1$ and $RS=SR^2$ even without any rank assumption on the original columns.

## Three tests suffice

It is enough to show the following three parts of the kernel are zero.
$$
\begin{array}{c|cc}
 \text{mode} &\text{cycle condition}&\text{reflection condition}\\\hline
 +1 &Rz=z& Sz=z\\
 -1 &Rz=z& Sz=-z\\
 0 &(1+R+R^2)z=0& Sz=z
\end{array}
$$
The first two imply that the whole $R$-fixed kernel is zero by applying $1+S$ and $1-S$. In particular $(1+R+R^2)z=0$ on the kernel. If the last test also succeeds then $S$ acts as $-1$ throughout the kernel. But then $RS=SR^2$ gives $R=R^2$ there, so the kernel is fixed by $R$ and is zero.

Here are bases for the tests. Write $\epsilon$ for the reflection sign. At each allowed sixth-root index use
$$
                 F_s+\epsilon(-1)^s F'_s .
$$
When the sign on $F'_s$ is negative divide this column by $\delta$. This gives entries in the prime field in both cases.

- In mode $+1$ or $-1$ take $X_j+Y_j+Z_j$ for $\sigma_j=\epsilon$. Use all sixth-root indices $s\equiv2\bmod3$.
- In mode zero take all $X_j+\sigma_j Y_j-(1+\sigma_j)Z_j$. Use all sixth-root indices $s\not\equiv2\bmod3$.

The cusp statements follow by taking the sum of the three coefficients in the third mode, and equating them in the first two. For the sixth roots use the two rotation eigenvalues above.

Only a subset of the available rows is needed. Take representatives $2,\ldots,g+1$ under $u\mapsto1-u$. Group by the orbits also allowing $u\mapsto (u-1)/u$. For each group keep one representative in modes $\pm1$ and two in mode zero, with all three values of $t$. To specify the order start at the least unused representative and follow the cycle, replacing each image by its reflection representative and discarding repeats. There is one group of two representatives from the three parameters $2,-1,1/2$, and the rest have three. There are no fixed parameters of the three-cycle since the sixth roots are nonsplit. Independence on the selected rows suffices.

## Two tests when one cusp is large

Suppose the ordered cusp counts are $A\ge B\ge C$ with $A>g$. Arrange the largest at the third cusp and let $h_0$ be the number at each sixth root. Put $L=\max(B,2h_0)$. Then $A+L+6\le p$ and $L\le g-6$. For the terms at the third cusp including all corrections, $W_t$ is a polynomial in $u$ of degree at most $A-1$ by [the correction bound](nested.md#coefficient-equations). Sum over all allowed $u$ with the weight
$$
                       u(1-u)(2u-1)^i,\qquad 0\le i\le L+3 .
$$
The third cusp disappears by the power sums, since its weighted degree is at most $p-2$ and the weight vanishes at the omitted finite arguments. This uses the [residue calculation's choice of tests](residual.md#replacing-the-finite-sum-by-residues) without computing residues.

For each $\epsilon=1,-1$, retain $i$ with $(-1)^i=\epsilon$. The sum on the remaining columns sees only their $\epsilon$ part under $S$, by reflection of $u$. Use the basis $X_j+\epsilon\sigma_j Y_j$ for $1\le j\le L$ and the same sixth-root combinations as above for all $0\le s<\lfloor L/2\rfloor$. The computation sums on representatives and gives $1/2$ weight to $u=1/2$, which divides the full sum by two. At $L=0$ no unknowns remain.

Use one matrix per sign for all $L$ through $g-6$. Introduce the column of order $j$ at cost $j$, followed at even $j$ by the sixth-root column $s=j/2-1$. Order the tests by $i$ and then $t$. At cost $j$ require independence using only the test prefix with $i\le j+3$. Then independence holds for every $L$. After both signs succeed, only the third cusp can remain. The $t=0$ polynomial there vanishes on $p-2$ arguments and hence identically. The compulsory highest term rules out corrections and the ordinary columns have distinct degrees, as in [the first elimination](nested.md#eliminating-a-large-cusp). In either case this contradicts the existence of a first nonzero digit unless all support was already on the centers.

## Constructing the matrices

The [implementation](direct.cpp) uses (22) for $X_j,Y_j,Z_j$. In the row for $Y_j$ use $\sigma_j$ times the row for $X_j$ at $1-u$. For each allowed $u$, put $a=[qu]$ in $1,\ldots,p-1$. Form the matrix
$$
                 D_{uq}=1_{a<q}\binom qa w^{2a-q},\qquad 1\le q<p .
$$
Multiply by $(q^e)$ with $0\le e\le g-3$. The product has entries $B_e(w;u)$ by definition. Take $B_{-1}=0$ by (23). For the sixth-root column multiply $B_{s+t}$ by $(u-w')^s$. The representation $w=(1+\delta)/2$ with $\delta^2=-3$ allows storage as twice the two coordinates on $1,\delta$. Since conjugation changes the sign of $\delta$, taking the first coordinate gives the sum of conjugates, and the second their difference divided by $\delta$.

The rank calculation stores unknowns as rows and tests as columns. The reduction divides each list of unknowns in two and performs these operations.

1. Reduce the first half to the identity on its selected tests.
2. Subtract the first half from the second with coefficients given by the latter's entries on those tests. This kills those positions on every remaining row.
3. Reduce the second half and use its pivots to clear the first half.

At most 32 rows are treated directly with forward and backward elimination. At each forward step the chosen pivot must be found within the test prefix for the cost of that row. The rank of **each prefix** follows by induction. At the split, every prefix extending into the second half permits all pivots of the first half. Clearing with those rows preserves independence, and the selected tests on the second half together with the first pivots give a nonsingular block triangular submatrix after the clearing. The last backward step need not preserve any leading submatrix since independence has already been checked. The program finally checks the identity on all selected columns.

### Exact arithmetic and replays

Every matrix product uses nonnegative integer inputs less than $p$, inner dimension $k\le10000$ and possibly subtraction from one reduced entry. The absolute values in ordinary dot products are bounded by $kp^2+p$. The short forward and backward reductions are bounded even before normalization by $32p^2+p$. Multiplication by an inverse after the short reduction is bounded by $(32p^2+p)p$. All these numbers are below $2^{53}$, so the additions, multiplications and fused multiply-adds in binary64 dot products are exact. The code checks the range and integrality of the output of each matrix product. Reductions are by integer remainders. The `INTEGER_PRODUCTS` variant uses signed 64-bit integer sums directly and requires no BLAS. The accelerated build assumes a binary64 implementation with ordinary dot products.

With python-flint and assertions enabled, on macOS run

```sh
c++ -O3 -std=c++17 direct.cpp -framework Accelerate -o /tmp/fermat-direct
c++ -O3 -std=c++17 -DINTEGER_PRODUCTS direct.cpp -o /tmp/fermat-direct-integer
export VECLIB_MAXIMUM_THREADS=1
python direct.py compare /tmp/fermat-direct /tmp/fermat-direct-integer
```

The [comparison](direct.py) computes the entries from the original triples and the powers of $a+w'c$ in the two-coordinate basis. On all eleven nonsplit primes from 29 through 113 the 137,130 entries agree with both implementations. It checks full rank with FLINT, including the individual cost prefixes in the large-cusp cases. Both C++ builds also agree on the records at 293, 503 and 1013.

[Direct.lean](Direct.lean) checks the reduction of any stable kernel to the three parts, the linear factor in the rotation, the sum and difference computation, the large cusp degree bound and the two bounds for exact representation. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Direct.lean` from `notes/uniform-fermat/lean`. The connection to the arithmetic, matrix construction and elimination are outside Lean.

## Recorded ranks

At each of the 333 nonsplit primes from 29 through 4973 all three ordinary tests have full rank and both tests with the large cusp removed succeed at every positive prefix. These 771,126 prefix checks count the two signs at $L=1,\ldots,g-6$. The earlier [difference tests](nested.md) also count the two empty prefixes at $L=0$.

The [records](direct.txt) give $p$ followed by five pairs in order $+1,-1,0$ for the ordinary tests, then $+1,-1$ for the large cusp. Each pair consists of the rank and the minimum over the unknowns of the number of permitted test positions after the chosen pivot. A record requires all the individual pivot checks. The audit alone checks the prime list, ranks and bounds on the recorded minima.

```sh
python direct.py /tmp/fermat-direct 29 5000 > /tmp/fermat-direct.txt
python direct.py audit /tmp/fermat-direct.txt 5000
cmp /tmp/fermat-direct.txt direct.txt
```
