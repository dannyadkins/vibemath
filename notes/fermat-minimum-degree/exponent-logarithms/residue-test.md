# A weighted congruence for the nonstandard orbits

**Computer-assisted proof draft.** Put $N=p-5$ if $p\equiv5\bmod6$ and $N=p-7$ otherwise. The proposed theorem is $D(p)=N$ at the exponents in [the table](#finite-results). The congruence here applies before proving any permutation symmetry in characteristic zero. In particular the method allows repeated roots of the residual polynomial and avoids auxiliary primes. It uses the [local logarithm construction](README.md), the [disk through the three cusps](fourth.md) and the [two-step descent](six.md). The argument has not been independently reviewed or fully formalized.

## Passing from residue classes to the logarithm digit

Let $p$ be regular, $g=(p-1)/2>14$, and let $D$ be a rational effective divisor of degree at most $d=N-1$. Use [permutation symmetry modulo the exponent](../cyclotomic-reduction/exponent-orbits.md). Outside the three cusps the reductions lie at the roots of
$$
 P_p(S)=\frac{S^p+(1-S)^p-1}{p}\bmod p .
$$
Their multiplicities are constant on orbits under Frobenius and $S\mapsto1-S,1/S$. The two sixth-root centers have equal multiplicity. For each other noncuspidal orbit $O_j$ let $n_j=|O_j|$, $h_j$ its monic polynomial with **simple** roots and $m_j$ its multiplicity in the reduction of $D$. The multiplicity of $h_j$ in the distinguished-line polynomial need not be one and is not a bound on $m_j$.

Choose a wild quotient $r$ that passes the reference checks for the six equations. Push $D$ to $H_r$ and subtract the same degree at its point over infinity. Denote the resulting rational class by $E$. We calculate the reduction of $\log E$ directly.

* Each cusp cluster contributes zero modulo $p$. Subtract the corresponding cusp centers first. Their images differ from infinity by torsion. The [integrated cusp estimate](README.md#at-a-cusp) gives valuation at least one for the sum over the cluster, even when more than $g$ conjugates reduce to one cusp. This uses the rationality of the cluster over $\mathbb Q_p$.
* At a noncuspidal reduction $\bar x$, write $x^p+y^p=1$ in the chart $Z=-1$. Then $\bar y=1-\bar x$. We have $\bar x\ne1/(1+r)$ by wildness, as in the [fourth calculation](fourth.md#an-analytic-disk-through-the-three-cusps). The equation $s(1-s)^r=xy^r$ has a unique solution reducing to $\bar x$ by its unit derivative. It is in the field of the point. Its ramification index $e$ is at most $d<p$, so $v_p(y-(1-s))\ge1/e$ and
  $$
  v_p(y^p-(1-s)^p)\ \ge\ \min(1+1/e,p/e)>1 .
  $$
  Thus $W=((y/(1-s))^p-1)/p$ has positive valuation. It satisfies the disk equation there with $X=1/(1-(r+1)s)$ a unit. The integral solution is unique by the unit derivative and linear reduction in $W$. Consequently the actual image point belongs to that disk. The primitive there is integral, so its reduction depends only on the reduction of $X$. This works even when the center is a multiple root of $P_p$.

This proves integrality of $\log E$. Apply the six equations to $pE$ at level $n=1$. They constrain exactly the digit just calculated. Denote the last linear functional by $\mathcal L(z)=R_7-A_5R_6$, with the reference directions and normalization of [equation (6)](six.md). The sixth-root pair contributes a multiple of $w$, which this functional kills.

For a block polynomial $h$ put $f(T)=h((1-T)/(1+r))$ over $\mathbb F_p$. The powers of the corresponding arguments $X$ have sums
$$
 S_m=[T^m]\frac{-T f'(T)}{f(T)}\qquad(1\le m\le p-2).
$$
With $u=-1/r$ choose $a,b$ from $a+b u^m=S_m$ for $m=1,2$. The integral digit of the sum, after division by $C_i$ and the common nonzero scalar $(1+r)/r$, is
$$
 B_i(h)=\sum_{m=1}^{p-2}\frac{S_m-a-bu^m}{m}
 [X^{m-1}](X-1)^{i-1}(X+1/r)^{b_i-1}X^{p-i-b_i-1}.
$$
Indeed the whole block is Frobenius stable, so sums of $X^p,X^{2p}$ equal those of $X,X^2$. This is precisely the quadratic correction for integration in [the disk calculation](fourth.md#integrating-modulo-the-exponent). Change basis by applying the inverse Vandermonde matrix $(i^k)_{i\in I_r,-1\le k\le g-2}$. Write $a_j$ for the value of $\mathcal L$ on the result for $h_j$. We obtain the single congruence
$$
                     \sum_j m_j a_j=0\bmod p . \tag{8}
$$
The earlier five functionals vanish separately on every computed block. The sixth often distinguishes blocks.

## A finite degree certificate

Choose labels $b(x)$ on $\mathbb F_p$ satisfying
$$
 b(a_j)\le n_j,\qquad b(x+a_j)\le b(x)+n_j
$$
for every $x$ and $j$. A nonempty list of blocks, with repetitions, then has degree at least the label of its sum by induction. In particular $b(0)$ is a lower bound on $\sum_j m_j n_j$ for every nonzero solution of (8). The program finds labels by shortest paths starting with a **nonempty** block and checks every displayed inequality. [Lean verifies the implication](OrbitBound.lean). When $b(0)=N$, any divisor in the degree range reduces to the five standard points only.

For example at 83 the two block sizes are $6,66$, with weights $73,20$. Equation (8) says $m_1=2m_2\bmod83$. Under the degree bound this forces either the empty solution or degree at least $2\cdot6+66=78$. The degree-six block really is double on the distinguished line. At 107 the sizes are $12,12,78$ and the weights are $58,9,40$. The minimum cost of a nonempty return is 102.

It remains to exclude nonstandard lifts in the five disks. We use [the ordinary and large-cusp tests](README.md#the-finite-rank-certificates) with the first three equations and **all** wild quotients. The ordinary matrix must have full column rank. On each interval $[L,H]$ the ordinary columns $L,\ldots,H$ of the largest cusp must be independent modulo all other allowed columns. These tests pass in every row below. The residual polynomial over $\mathbb Q$ supplies a non-torsion point of degree at most $N$, hence of degree exactly $N$ by the exclusion. This also proves its irreducibility in each case.

## Finite results

The table gives $p$, the proposed minimum and all block sizes and weights at $r=2$. Each block occurs once in the distinguished-line reduction except at the exponents marked in the multiplicity column. Block order is by degree and then by coefficient tuple starting with the constant.

| $p$ | $D(p)$ | Sizes | Weights | Line multiplicities |
|---:|---:|:---|:---|:---|
| 41 | 36 | 18, 18 | 12, 29 | all one |
| 43 | 36 | 6, 6, 24 | 27, 13, 3 | all one |
| 47 | 42 | 6, 36 | 14, 33 | all one |
| 53 | 48 | 6, 42 | 29, 24 | all one |
| 71 | 66 | 6, 12, 24, 24 | 35, 41, 52, 14 | all one |
| 73 | 66 | 18, 24, 24 | 15, 52, 6 | all one |
| 83 | 78 | 6, 66 | 73, 20 | 2, 1 |
| 89 | 84 | 36, 48 | 21, 68 | all one |
| 107 | 102 | 12, 12, 78 | 58, 9, 40 | all one |
| 127 | 120 | 6, 114 | 64, 63 | all one |
| 137 | 132 | 6, 42, 84 | 90, 108, 76 | all one |
| 139 | 132 | 132 | 0 | all one |
| 163 | 156 | 12, 36, 54, 54 | 19, 1, 99, 44 | all one |
| 167 | 162 | 24, 138 | 6, 161 | all one |
| 173 | 168 | 18, 42, 42, 66 | 34, 83, 39, 17 | all one |
| 181 | 174 | 174 | 0 | all one |
| 197 | 192 | 30, 60, 102 | 111, 3, 83 | all one |
| 199 | 192 | 72, 120 | 36, 163 | all one |
| 211 | 204 | 6, 30, 36, 132 | 119, 48, 4, 40 | all one |
| 239 | 234 | 24, 36, 174 | 169, 151, 158 | all one |
| 241 | 234 | 12, 78, 144 | 206, 227, 49 | all one |
| 251 | 246 | 30, 84, 132 | 203, 223, 76 | all one |
| 277 | 270 | 36, 42, 192 | 251, 174, 129 | all one |
| 313 | 306 | 24, 108, 174 | 209, 214, 203 | all one |
| 317 | 312 | 6, 72, 234 | 138, 83, 96 | all one |
| 337 | 330 | 6, 90, 228 | 181, 76, 236 | 2, 1, 1 |
| 383 | 378 | 66, 66, 246 | 318, 268, 180 | all one |
| 503 | 498 | 6, 492 | 330, 173 | all one |
| 569 | 564 | 30, 186, 348 | 304, 236, 29 | all one |
| 739 | 732 | 54, 678 | 34, 705 | all one |
| 823 | 816 | 42, 774 | 73, 750 | all one |
| 829 | 822 | 102, 204, 516 | 80, 127, 622 | all one |
| 853 | 846 | 18, 48, 180, 192, 408 | 823, 739, 715, 280, 2 | all one |
| 859 | 852 | 6, 390, 456 | 525, 806, 387 | all one |
| 947 | 942 | 420, 522 | 144, 803 | all one |
| 967 | 960 | 42, 156, 378, 384 | 574, 840, 775, 712 | all one |
| 983 | 978 | 90, 240, 270, 378 | 790, 854, 394, 911 | all one |
| 991 | 984 | 12, 456, 516 | 261, 96, 634 | all one |

## Implementation and checks

Run `python residue_test.py` with python-flint and a C++17 compiler. [The driver](residue_test.py) verifies regularity by exact Bernoulli arithmetic, computes the orbit polynomials from the line section, checks all digit and label conditions above, runs the rank tests and verifies that the intervals cover $g+1$ through $d$. The weighted sum with the actual line multiplicities must vanish as a positive control. The disk evaluation of the quadratic block must reproduce the separate sixth-root calculation.

[The rank program](fast_rank.cpp) computes the three rows independently by Lagrange interpolation. Specifically the weights at $i$ are the first three coefficients of
$$
 \frac{i}{C_i}\prod_{j\in I_r\setminus\{i\}}\frac{T-j}{i-j}.
$$
Multiplying the original basis by $i$ explains the starting index zero. For the rank test maintain a basis of linear forms killing the columns seen so far, initialized to the coordinate projections. Given another column $v$, find a form nonzero on $v$ and normalize it to $\beta(v)=1$. Replace every other form $q$ by $q-q(v)\beta$ and drop $\beta$. If all forms already vanish the column was dependent. Feeding the required columns last proves the desired rank drop exactly when each causes a deletion. This avoids storing the entire matrix of correction columns.

All entries of an input column are reduced. A stored dual row has undergone at most $m$ additions of multiples of reduced pivot rows for $m$ matrix rows, so each entry is bounded by $1+m(p-1)^2$. The code checks this fits in 32 bits and $mp<2^{32}$, hence the full dot product fits in 64 bits. The program bounds $p$ by 1,000 for its fixed-width arithmetic. This is an implementation limit. The mathematical criterion has no such limit.

Run [`python compare_fast.py`](compare_fast.py) to compare every entry and every interval rank against the python-flint calculation for $p=29,83,107,127,199$. These two implementations agree on all five tests.

From the pinned Lean project in `notes/uniform-fermat/lean` run

```
lake env lean ../../fermat-minimum-degree/exponent-logarithms/OrbitBound.lean
lake env lean ../../fermat-minimum-degree/exponent-logarithms/OrbitCertificates.lean
```

[OrbitCertificates.lean](OrbitCertificates.lean) checks **all 38 numerical bounds**. Each `Bound p N moves` quantifies over arbitrary nonempty lists of the displayed (size, weight) pairs whose weights sum to zero modulo $p$. Each label occupies ten bits, read as `(bits >>> (10*x)) % 1024`. Lean checks the initial inequalities, every transition over `List.range p` and the label at zero by `decide +kernel`. The Python driver verifies agreement of the Lean statements and packed labels with its own calculations. Derivation of weights from the geometry and matrix rank calculations remain outside Lean.

The criterion has limitations. For example, at 61 this one congruence only forces degree at least 36 on the nonstandard part, below the desired 54. The method has not established the exact minimum for every regular prime.
