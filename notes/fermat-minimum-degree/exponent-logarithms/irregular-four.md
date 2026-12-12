# Controlling a loss of divisibility information at irregular primes

**Computer-assisted proof draft.** This extends the [first irregular case](thirty-seven.md) by using [the fourth descent comparison](ninth.md) on an exceptional global unit. The proposed minima in the table below include all five irregular exponents strictly between 37 and 149. These results need independent review, in particular of the fourth descent.

Let $P=p-1$, $g=P/2$ and use $K,F,E,\pi$ as in the fourth descent. Define
$$
 J=\{P-i:2\le i\le P-2,\ i\text{ even},\ p\mid\operatorname{num} B_i\}.
$$
The argument here uses $8\le j\le P-8$ for all $j\in J$ and
$$
 P-k-3\notin\{j+1:j\in J\}\quad(k\in J\cup\{2,4,6\}). \tag{14}
$$
These conditions are checked in each case. Only the cases in the table are asserted.

## Where divisibility can change

By [Hart, Harvey and Ong, introduction (2) and (3)](https://arxiv.org/pdf/1605.02398#page=1), the real class group has no $p$-part at these exponents. By [Herbrand's theorem](https://math.berkeley.edu/~ribet/Articles/invent_34.pdf) the only possible characters of the $p$-part of the cyclotomic class group are $j+1$ for $j\in J$. We need only this restriction on the characters.

Use the global and local free modules of [the first irregular calculation](thirty-seven.md#where-a-jump-can-start) for a wild quotient $A_r$. The third kernel is rational over $K$ and the fourth kernel has field obtained by adjoining a $p$th root of a cyclotomic unit of character $-2$ by [Greenberg's formula as stated by McCallum and Tzermias, (2.2)](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf#page=4). The unit calculation below gives a nonzero local line at $-2$. One can also check nontriviality of the fourth action for each quotient directly by the cubic coefficient at the split prime in the table. The mixed third moment there is nonzero. Thus the global and local torsion in the completions are both the third kernel. This uses cyclicity over the completed cyclotomic ring, since any point of exact fourth order in this filtration would generate the fourth kernel.

Use the first Kummer map $\kappa_1$ on divisors defined by $1-t$. It is injective on the first quotient before removal of torsion. The [local image theorem of Shu, 4.8 and proof of 4.11](https://arxiv.org/pdf/1809.09285#page=32) excludes valuation and the root-of-unity line. The image of a global class is a virtual unit and can have odd character only at a class-group character. The trivial character is absent as well by the norm on units. Hence global depths of nonzero invariant classes in the free quotient cannot be $-1,0,1,3,5$ modulo $P$.

Suppose that the local depth exceeds the finite global depth $nP+j$ with $0\le j<P$, allowing a zero local image. Divide globally at that depth and lift the resulting primitive class to character $-j$. Any nonzero first quotient in the kernel of localization has character $-j$ with $j\in J$. Indeed its Kummer extension is everywhere unramified, so the Kummer pairing with the class group gives the assertion. This remains true after removing torsion since one can subtract the global torsion giving a local torsion image. At the exceptional characters no such subtraction is needed. They are disjoint from the torsion characters $0,-1,-2$. Thus the first evaluation of the lift $y$ is a nonzero global real unit class of character $-j$ trivial in $F$.

## Two families of symbols

Put $\eta_a=\zeta^a+\zeta^{-a}$ and $X_a=(2-\eta_a)/(2-\eta_1)$. Define $e_i$ for even $2\le i\le P-2$ by
$$
 [X_a]=\sum_i(a^i-1)e_i,\qquad 2\le a\le g
$$
in the real units modulo $p$th powers. Here square brackets on units denote power classes. The coefficient matrix is invertible, and substitution $\sigma_b[X_a]=[X_{ab}]-[X_b]$ gives the characters. The local log matrix of the $e_i$ in the even indices is diagonal, with zeros exactly at $i=P-j$ for $j\in J$. These zero columns are detected at a split prime $q$ by the power digit $l$ of [the fourth descent calculation](ninth.md#checks-and-numerical-results). In particular all $e_i$ are independent globally, so form a basis by the unit rank. The diagonal entries will be denoted by $s_i$.

Use both families of symbols
$$
 x=X_a,\qquad x=-\eta_a/\eta_1,\qquad 2\le a\le g.
$$
These have $x$ and $1-x$ real units. For the first family the coordinates of the two units at $i$ are $a^i-1$ and $((a+1)^i+(a-1)^i-2)/2$. This follows by factoring the difference of the two $\eta$ values. For the second let $B_i(b)=((4b)^i-(2b)^i)/2$. The coordinates are
$$
 B_i(a)-B_i(1),\qquad
 B_i((a+1)/2)+B_i((a-1)/2)-B_i(1).
$$
Indeed $\eta_b^2=(2-\eta_{4b})/(2-\eta_{2b})$ and $\eta_a+\eta_1=\eta_{(a+1)/2}\eta_{(a-1)/2}$ with indices modulo $p$. This second family supplies additional exterior products using units only. Working in the **global** basis is essential when a locally invisible column occurs.

For each $k$ used put $m=P-k-2$. Form the rows of the exterior product of the two coordinate vectors at all pairs $i<i'$ with $i+i'\equiv m\bmod P$. Append the value of the local analytic function $\mathcal R_m$ computed by [formula (13)](ninth.md#computing-the-analytic-function). For the second family the formal constant coefficients of $x,1-x$ are $-1,2$. Row reduction checks that the coordinate vector at the pair $(P-k,P-2)$ occurs and the appended column does not increase the rank. Denote its value at that vector by $t_k$. In particular there is a combination $\Xi_k$ of the projected symbols with global boundary $e_{P-k}\wedge e_{P-2}$ and $\mathcal R_m(\Xi_k)=t_k$.

## The bound on the increase of depth

Take $k=j\in J$. The comparison (10) of [the fourth descent](ninth.md#a-comparison-on-the-real-local-field) is local and does not use regularity. Its proof works for any even $6\le m\le P-6$ here. In fact with $h=m/2$ one has $3\le h\le g-3$, so $h+g<p$, $p<h+2g<2p$, and $h+3g<2p$. These are the same denominator bounds. The normalization test with $x=\pi^{m+P}$ still applies. The fourth evaluation on $y$ and the global relation (11) also apply. The only global character used in the final vanishing is $m-1=P-j-3$, excluded by (14). The extension class $U$ and $\kappa_1(y)$ are nonzero multiples of $e_{P-2}$ and $e_{P-j}$ respectively.

In particular some nonzero scalar multiple $\Xi$ of $\Xi_j$ has boundary $U\wedge\kappa_1(y)$. Its boundary vanishes locally. Hence
$$
 \lambda(\kappa_4(y))=-r_\tau(\Xi)=m\mathcal R_m(\Xi)\ne0
$$
whenever $t_j\ne0$. No calculation on the small analytic disk at index $j$ is required. If the increase of depth were at least four, the local free image of $y$ would be divisible by $\pi^4$. In character $-j$ there is no torsion ambiguity, so the full local image would be divisible by $\pi^4$ and the fourth evaluation would vanish. This proves
$$
 \text{global depth }nP+j\quad\Longrightarrow\quad
 \text{local depth at most } nP+j+3
$$
at every exceptional $j$ in the table. All other depths are unchanged. In particular no nonzero invariant global free class becomes zero locally.

## Returning to the lower coordinates

An increase affects only depths with residues between $8$ and $P-5$. Thus the exclusions of $-1,0,1,3,5$ hold locally too. Moreover if an invariant global class has local depth at least $nP+k$ with $k=4$ or $6$, its global depth is at least $nP+k$. Indeed an earlier increase starting below this threshold would have to start in a preceding period, which it cannot leave. These are the only divisibility implications needed in the three, four, six and seven equations. For the two-step descent the odd outputs at $-5,-7$ cannot be class-group characters by the upper bound on $J$. For the fourth descent at small indices the required vanishing follows from (14). The first characters $-2,-4,-6$ have nonzero local coefficients, so the normalization there uses
$$
 b_k=-t_k/(s_{P-k}s_{P-2})\quad(k=4,6).
$$
As before $C_4\ne C_2$ in each use of (9), and the scale from the reference classes agrees with the split-prime computation. At the witness prime the sum of $l(t)^2 l(1-t)$ over $t\ne0,1$ equals the sum with $t,1-t$ exchanged. The pure cubic sums vanish. Thus the cubic coefficient for each $r$ is that mixed sum times $r(1+r)/2$ and is nonzero for all $1\le r\le p-2$.

Use [specialization symmetry at irregular exponents](../cyclotomic-reduction/irregular-symmetry.md). The membership of noncuspidal lifts in the disk, the evaluation on simple blocks and the standard-disk tests are local as in [the weighted congruence](residue-test.md). At 59 use six rows for the standard-disk matrices. The ordinary matrix is $270\times148$ of rank 148. On the intervals 30–41, 42–47, 48–53 the ranks drop from 125, 142, 258 to 113, 136, 252 respectively. The code passes each quotient parameter twice to the three-row grouping of the interval routine. For every other exponent in the table the original three rows suffice on the standard disks. The parameters for the nonstandard weights use $r=2$ when two congruences are needed.

## Finite results

The table lists the proposed minimum, exceptional depths with corresponding regulator values in the same order, the split witness prime and the number of weight congruences needed. With zero congruences the unique block has the full residual degree. In all other cases the congruences exclude every nonempty combination of lower degree. The upper bound is the distinguished line.

| $p$ | $D(p)$ | $j$ | $t_j$ | $q$ | Congruences |
|---:|---:|:---|:---|---:|---:|
| 59 | 54 | 14 | 25 | 709 | 2 |
| 67 | 60 | 8 | 44 | 269 | 0 |
| 101 | 96 | 32 | 54 | 607 | 2 |
| 103 | 96 | 78 | 38 | 619 | 2 |
| 131 | 126 | 108 | 118 | 263 | 1 |
| 157 | 150 | 94, 46 | 77, 78 | 1571 | 1 |
| 233 | 228 | 148 | 76 | 467 | 2 |
| 257 | 252 | 92 | 33 | 1543 | 2 |
| 263 | 258 | 162 | 172 | 1579 | 2 |
| 271 | 264 | 186 | 40 | 1627 | 1 |
| 283 | 276 | 262 | 262 | 1699 | 2 |
| 293 | 288 | 136 | 135 | 587 | 0 |
| 307 | 300 | 218 | 174 | 1229 | 2 |
| 347 | 342 | 66 | 141 | 2083 | 2 |
| 353 | 348 | 166, 52 | 83, 84 | 4943 | 2 |
| 379 | 372 | 278, 204 | 65, 33 | 4549 | 1 |
| 389 | 384 | 188 | 326 | 9337 | 1 |

## Reproduction

With python-flint and a C++17 compiler run `python irregular_four.py`. [The driver](irregular_four.py) checks the Bernoulli indices and moment ranks, both families of symbols, the split-prime witnesses, the regulator values, the ordinary and interval ranks and the statements of the Lean certificates. From `notes/uniform-fermat/lean` run

```sh
lake env lean ../../fermat-minimum-degree/exponent-logarithms/OrbitCertificates.lean
lake env lean ../../fermat-minimum-degree/exponent-logarithms/NinthCertificates.lean
```

The [one-weight](OrbitCertificates.lean) and [two-weight](NinthCertificates.lean) files verify the numerical lower bounds for arbitrary block multiplicities from the displayed inputs. In the single-block cases the dummy weight is zero. The proof that these inputs apply to the Fermat curve, including the class-group and regulator arguments, remains outside Lean.
