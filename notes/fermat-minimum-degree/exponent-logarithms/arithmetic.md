# Arithmetic orbit ranks at the 1,225 primes from 11 through 9973

**Computer-assisted proof draft.** At each of these primes, a rational effective divisor on the Fermat curve of degree at most $p-2$ has either no nonstandard reductions at $p$ or the entire nonstandard part of the distinguished line, counting its multiplicities. Also the first three binomial equations are available at all parameters for a divisor differing from the standard centers as in [the disk calculation](README.md#at-a-sixth-root-point).

In particular for **all 610 primes $11\le p<10000$ with $p\equiv1\bmod6$**, including 235 irregular primes, the proposed minimum is
$$
                                  D(p)=p-7.
$$
The same rank test now covers the 164 primes through 997, independently of the [cup product rows](lifted.md). The [enlarged matrices](rigidity.md) handle all 615 nonsplit primes in the range, giving $D(p)=p-5$ there and [classification through degree $p-2$](ten-thousand.md) in both cases. A [second calculation](two-operators.md) recovers all the arithmetic rows and exceptional values from two explicit Steinberg symbols. The calculations use no height inequality. The arithmetic and geometric proofs need independent review.

## Reducing to a matrix with few rows

Use the [notation of the global unit matrix](lifted.md). The assumptions on the real class group hold in the range of the [Hart–Harvey–Ong computation](https://arxiv.org/pdf/1605.02398#page=1). For each positive even $i<P$ with $p\mid B_i$ the script finds a prime $q\equiv1\bmod p$ with
$$
       \sum_{h=1}^{p-1} h^{-i}\ell_q(1-\bar\zeta^h)\ne0\pmod p,\qquad
       v^{(q-1)/p}=\bar\zeta^{\ell_q(v)} .
$$
This is the nonvanishing test for $C_i$ itself by the projector. At all other indices the local logarithm already detects it. The Bernoulli values here are computed from the series $T/(\exp(T)-1)$ through degree $p-2$ in characteristic $p$. The [symmetry test](irregular-table.md) is recomputed with these same indices, so only the plus class group assertion is taken from the large table calculation.

Remove any actual cusps. Use the permutation and Frobenius orbits of the nonstandard reductions, with one column per distinct irreducible factor of $T_p$. The number of columns $k$ is at most 17 in these computations. In forming moments, subtract half the total noncuspidal mass at each member of the standard sixth-root pair. This eliminates the pair from the list of unknowns, since its two multiplicities agree. It preserves all the linear equations by the control $G$. With zero total mass use [the Cauchy numerator](cauchy.md#the-arithmetic-blocks) to evaluate any linear form in the $A_j$ on the $k$ columns.

Whenever $s=p-j$ is missing, i.e. $p\mid B_s$, impose $A_j=0$ and retain a separate variable $Y_j$. Otherwise substitute $Y_j=s A_j/B_s$ from (95). Use equations (96) with $8\le n<2k+14$ and $p\nmid B_n$ for which the [weighted system](weighted.md) gives all exterior coefficients. No cup nonvanishing theorem is required. Stop as soon as the matrix $A$ and its submatrix $D$ on just the separate variables satisfy
$$
                       \operatorname{rank} A-\operatorname{rank} D=k-1.       \tag{104}
$$
This holds in all 1,225 cases. The script checks the two original controls for each equation and the line in the new variables. In fact the line has total noncuspidal mass $p-3=2(g-1)$, hence its separate coordinates are those of $L-(g-1)G$.

By rank-nullity the projection of the kernel to the $k$ multiplicities has dimension one: the projection kernel is exactly the kernel of $D$ embedded with zero multiplicities. The actual nonstandard multiplicities therefore agree modulo $p$ with a scalar times the line multiplicities. At least one simple block of degree at least six occurs on the line. At this block the scalar is represented by an integer $a$ with $6a<p$. The [integer argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree) applies at every block, so the degree contributed by nonstandard roots is $6a\deg T_p$. Twice $6\deg T_p$ exceeds $p-2$ throughout the range. This gives precisely the two alternatives asserted above.

## The depth bound at all quotient parameters

For regular primes use [the three equations](poles.md#all-quotient-parameters-at-regular-primes) directly. For irregular primes the script checks the conditions of [the bound on a loss of divisibility](irregular-four.md), with
$$
               J=\{P-i: p\mid B_i,\ 2\le i<P,\ i\text{ even}\}.
$$
Specifically every $h\in J$ is between $4$ and $P-8$, and $p\nmid B_{h+4}$ for $h\in J\cup\{2,4,6\}$. This is (14), since $P-h-3=j+1$ with $j=P-i$ is equivalent to $i=h+4$. At $n=h+4$ the required exterior vector is $e_{P-h}\wedge e_{P-2}$. Its value is the negative of the first entry in the solution of (102), by orientation. Each of the 631 values is nonzero. The prime $q$ above also detects the character $P-2$ and the mixed cubic coefficient of the Jacobi sum. Indeed the script tests $\sum_{v\ne0,1}\ell_q(v)^2\ell_q(1-v)\ne0$ and the vanishing of the pure cubic sum. Swapping $v,1-v$ handles the other terms, giving nonvanishing for every $r\ne0,-1$ by the factor $r(1+r)$.

There is one index below eight, $h=4$ at $p=37$. In this application we need to exclude only $-1,0,1$ modulo $P$. The proof of the bound on the increase of depth still applies. The input character $-4$ is disjoint from the torsion characters, the fourth evaluation has character $P-7=29$ distinct from the class group character $5$, and $m=P-6=30$ lies in the comparison range. At $n=8$ the weighted calculation gives $15$ on $e_{32}\wedge e_{34}$, with witness prime 149. A jump can take depth $4$ only through $7$ in the same period. The stronger exclusions or division at depth six used in the earlier irregular calculation are unnecessary here.

For clarity the depth argument applies also to the parameters omitted in the original wild sample. The [local image in Shu, Theorem 4.8 and proof of Theorem 4.11](https://arxiv.org/pdf/1809.09285#page=32) excludes both the valuation and the root-of-unity generator also in the case $B\equiv0$ there. The third kernel is rational over $K$ and the fourth action is nontrivial by the cubic test just given. Its class is a nonzero multiple of $e_{P-2}$ by the unit hypothesis and the vanishing of the even class group. It remains nonzero locally as $2\notin J$. Thus the local and global torsion used in the depth argument agree. The [fourth evaluation](irregular-four.md#the-bound-on-the-increase-of-depth) on a primitive global class at an invisible character uses only the extension class and the globally nonzero but locally invisible unit. It requires no choice of analytic graph on the quotient. Hence in the extra case too every possible increase in depth starts at a residue in $J$ and is at most three. The residues $-1,0,1$ stay excluded. For the leading local classes at those indices take [the graph with a critical-point lift](poles.md#all-quotient-parameters-at-regular-primes) in the extra case. This gives the three equations (21) for all $u\ne0,1$.

When $p\equiv1\bmod6$, a point of smaller degree than $p-7=6\deg T_p$ would have only standard reductions by (104). Apply [the split pole argument](poles.md#the-pole-count), including the correction at a large cusp. All support is then standard already in characteristic zero. The distinguished line supplies the reverse inequality, proving the displayed minimum subject to these proof drafts.

## Verification

Run `python arithmetic.py` with python-flint, assertions enabled and a C++17 compiler. The [script](arithmetic.py) verifies the prime list, computes the [recorded results](arithmetic.txt) and checks agreement line by line. For independent runs on parts of the range, `--parts 3 --part 0` and similarly 1 and 2 partition the primes. The columns record $p$, witness $q$ (zero when regular), $k$, number of rows used from (96), last index $n$, residual rank deficit, success of the depth hypotheses, exceptional depths and their regulator values. A failed depth check would have success flag zero. A missing value in this check is treated as zero.

| Residue modulo six | Primes | Irregular primes | Exceptional depths | Rows from (96) | Largest $n$ for (104) |
|---:|---:|---:|---:|---:|---:|
| 1 | 610 | 235 | 291 | 3,166 | 36 |
| 5 | 615 | 262 | 340 | 3,282 | 36 |

The projected kernel implication (104) is [checked in Lean](Weighted.lean) for an arbitrary matrix and its designated auxiliary columns. [Lifted.lean](Lifted.lean) checks the integer lifting step. The conversion from an exponent to the matrix, its numerical rank and the arithmetic arguments are outside Lean. The finite checks of (104) do not prove this rank at a general prime.
