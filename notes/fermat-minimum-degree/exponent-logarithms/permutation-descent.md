# From permutation symmetry to an obstruction at a second prime

**Computer-assisted proof draft.** On $F_p:X^p+Y^p+Z^p=0$, the following are the proposed exact minima for the degree over $\mathbb Q$ of a non-torsion point. The argument uses regularity, the [three logarithm constraints and the five-point exclusion](README.md), and finite-field computations. It uses neither height conjectures nor an auxiliary class-number hypothesis.

| $p$ | $D(p)$ | Sizes of the nonstandard orbits in characteristic $p$ | Second prime $q$ |
|---:|---:|---|---:|
| 31 | 24 | 6, 18 | 2 |
| 41 | 36 | 18, 18 | 83 |
| 43 | 36 | 6, 6, 24 | 173 |
| 53 | 48 | 6, 42 | 107 |
| 73 | 66 | 18, 24, 24 | 2 |
| 89 | 84 | 36, 48 | 2 |

Set $d=p-6$ for $p\equiv5\bmod6$, $d=p-8$ otherwise. At every prime in the table, every point of degree at most $d$ is standard. The residual polynomial on $X+Y+Z=0$ gives the matching upper bound $d+1$, just as in the single-orbit cases. The issue here is that reduction at $p$ alone allows a proper subset of the residual roots.

## Rigidity under permutations in characteristic zero

This step also works at 17, 47 and 61. The [degree-eight calculation](sixty-one.md) completes the exclusion at 61. Including the [fourth coordinate](fourth.md) in the same matrices extends it to 71 and 107. The [degree-ten calculation](seventy-one.md) completes the exclusion at 71. The [deeper descent](six.md) extends the symmetry test to 97, 109, 113 and 127, including a joint use of the cycle and swap at 113. It completes the binary exclusion at 127. The [powered ratio calculation](forty-seven.md) gives the additional tests for 47. Take a rational closed non-torsion point of degree at most $d$ and let $D$ be its geometric orbit. It is disjoint from the standard points. The [specialization theorem](../cyclotomic-reduction/exponent-orbits.md) gives invariance of the noncuspidal reduction under permutations. At least one nonstandard orbit occurs by the five-point exclusion. The cyclic logarithm argument will show that **$D$ itself is invariant under every permutation**.

Denote the multiplicities of the nonstandard orbits by $m_j$ and their sizes by $n_j$. The number of geometric conjugates away from the five standard disks is $N=\sum n_jm_j$, leaving at most $c=d-N$ in those disks. In all computations the nonstandard orbits are disjoint, stable under Frobenius and have size divisible by six. There is no nonstandard center fixed by a nonidentity permutation. The possible equal-coordinate centers would require $2^{p-1}=1\bmod p^2$, ruled out by the wild test at $r=1$ at the primes under consideration. A center fixed projectively by a 3-cycle is the standard sixth-root pair, or has three equal coordinates, impossible on $L$.

### Comparing two divisors

For a permutation $\tau$, use the pushforward of $D-\tau D$ after padding by rational cusp centers so that the two sides have the same number of points in every disk. Padding can be made separately at each cusp by raising the two counts to their maximum. The resulting divisor class is rational and has degree zero. In particular this comparison requires no rational choice of lifts of the separate nonstandard orbits.

At a geometric torus center $(t,1-t,-1)$ of the reduction, choose an unramified lift on the Fermat curve. For nonstandard centers this is available by simple-root Hensel lifting on the distinguished line. Use the same lift for both sides. The graph and the integrated power-sum estimates of the [first calculation](README.md#at-a-sixth-root-point) hold with $t$ replacing $w$ in (4) and
$$
 \alpha=-t^p/(1-t)^p.
$$
Indeed the defining graph has the same form at any unit lift and the value of its scalar modulo $p$ is the one displayed. Each geometric multiplicity is at most $d/2$ at the sixth-root pair and $d/6$ at a nonstandard center. For each block with monic orbit polynomial $h_j$ work in $\mathbb F_p[t]/h_j$ and take the $n_j$ coefficient columns of (4) for each order $1,\ldots,m_j$. These columns account for all signed sums at the geometric centers since evaluation at the distinct roots gives an invertible matrix over the algebraic closure.

For clarity, write $Q_1,Q_2$ for the two parameter polynomials $\prod(1-z_iT)$ in one disk. If the systems of polynomials differ, use $n\ge1$ minimal among the valuations of coefficients of $Q_1-Q_2$ in all disks. In the Newton expansion of the difference of the power sums, a product of $b$ coefficients now has valuation at least $n+b-1$ by telescoping. Thus at parameter index $l$ in a disk of capacity $s$, the estimate is $n+\lceil l/s\rceil-1$. This suffices for all the torus estimates since the excess $\lceil l/s\rceil-1$ was already sufficient at $n=1$. Through index $s$ the digit divided by $l$ is the negative of the coefficient difference divided by $p^n$, reduced modulo $p$.

The same estimate applies in (2) at the cusps. Terms with $j\ge p-1$ vanish at the digit in question. For $1\le j<p-1$ a surviving product must use exactly $j+1$ coefficients. One is a difference of valuation $n$, the other $j$ have valuation one. If the index of the difference is at most $s$ and the indices of the valuation-one factors are at most $u$, this requires $a+pj\le s+ju$.

### The cycle and the swap

First use the cycle moving the $X$ cusp to the $Y$ cusp and the $Y$ cusp to the $Z$ cusp. Label the cusps so the greatest count $s$ occurs at $X$. The cyclic chart parameters agree exactly under this cycle. Write $X_a,Y_a,Z_a$ for the three ordinary cusp columns after imposing the three conditions per retained cyclic quotient. The ordinary cusp contribution of $D-\tau D$ is a combination of $X_a-Y_a$ and $Y_a-Z_a$, with coefficients given respectively by the $X$ minus $Z$ and $Y$ minus $Z$ parameter digits of $D$. Padding with zeros leaves the polynomials unchanged.

If $n>1$ the three cusp polynomials coincide modulo $p^2$. Every coefficient of valuation one then has index at most the smallest cusp count $u$, with $s+u\le c<p$. Hence $s+ju<pj$ for $j\ge1$, so there is no correction in (2). For $n=1$ there is also no correction if all indices of valuation-one coefficients are at most $g=(p-1)/2$, since then even the index of the difference is at most $g$.

In these ordinary cases split $s$ into the intervals $[0,\lfloor c/2\rfloor]$ and $[\lfloor c/2\rfloor+1,c]$. On $[L,H]$ use the first $H$ columns of $X-Y$ and the first $\min(H,c-L)$ of $Y-Z$. The latter bound follows since at most $c-L$ points are left outside the largest cusp among the standard disks. Use $\lfloor(c-L)/2\rfloor$ orders for the sixth-root pair and all the nonstandard columns. The matrix has full column rank. Thus every difference digit is zero, contradicting minimality of $n$.

If $n=1$ and the greatest index $m$ of valuation one exceeds $g$, it occurs only at the $X$ cusp. Use the first $m$ columns of $X-Y$, the first $c-m$ of $Y-Z$, the first $\lfloor(c-m)/2\rfloor$ orders of the pair and all nonstandard columns. As in (3), append columns for $1\le a\le m-j(p-m)$, $j\ge1$, given on the $r$-block by
$$
 (ra)^j X_a-((-1-1/r)a)^j Y_a.
$$
Indeed at the $Y$ cusp the cyclic order of the weights is $(b,i',i)$ with $i'=-i-b\bmod p$, so its second exponent divided by its first equals $-1-1/r$. The higher power sums coming from the large cusp are shared by the two charts. Deleting ordinary column $m$ of $X-Y$ drops rank by one in every test. Its digit must therefore vanish, impossible.

This proves equality of the padded systems in every disk. The graph parameters recover the points. Since $D$ and $\tau D$ contain no actual cusps, equality after padding implies equality before padding. The three cusp counts now agree. Compare with a transposition using three separate cusp lists of length $\lfloor c/3\rfloor$, the pair through $\lfloor c/2\rfloor$ and the nonstandard columns. The cusp counts are below $p/2$ so there are no corrections. Again full column rank proves equality. The same last matrix proves uniqueness for two permutation-invariant divisors disjoint from the standard points with the same nonstandard multiplicities and degrees at most $d$. For this last comparison pad at the standard pair as well, by equal numbers at the two centers.

The [permutation certificate](permutations.py) checks all positive nonstandard multiplicity patterns. For $17,31,41,43,47,53,61,71,73,89,107$ their counts are $2,4,2,23,7,8,232,79,12,3,47$ respectively. The other counts and additional rank test are given in [the two-step calculation](six.md#symmetry-tests-and-degree-120-at-exponent-127).

## From a full permutation orbit to power classes

A non-torsion point here has trivial stabilizer. A transposition fixing it would give equal coordinates, with the remaining ratio a $p$th root of $-2$, of degree $p$ by Eisenstein. A 3-cycle would give torsion. Thus $D$ is the full set of orderings of an effective divisor of degree $k=\deg D/6$ on the permutation quotient. The quotient is represented by unordered triples up to scaling. The reductions of the $k$ triples at $p$ include $a$ cusp orbits and $b$ sixth-root orbits, giving $2a$ copies of each cusp and $3b$ of each sixth-root point in the ordered divisor. Hence
$$
 k=a+b+\sum_j m_j n_j/6 \ \le\ \lfloor d/6\rfloor .
$$

Write $K^+=\mathbb Q(\zeta+\zeta^{-1})$ for $\zeta=\zeta_p$, and $\eta_i=\zeta^i+\zeta^{-i}$, $1\le i\le g$. For elementary symmetric coordinates $(s,B,C)$ of a triple $(x,y,z)$ put
$$
 H_e=\prod_{\{u,v\}\subset\{x,y,z\}}(u^2+euv+v^2)
 =(e-2)(s^3 C+B^3)+(sB)^2+(e^2-5e+4)sBC+(e-1)^3 C^2 .
$$
The product counts the three pairs of positions. Let $H(e)$ denote the product over the $k$ triples, understood up to scalar. Ratios $H(\eta_i)/H(\eta_l)$ belong to $K^+$ by Galois invariance. [Lean verification of the identity](../twentynine/CuspidalDescent.lean)

These ratios have valuations divisible by $p$ away from $p$. In a splitting field of all conjugates over the cyclotomic field, normalize each triple locally. At least two coordinates are units. A factor $x+\zeta^i y$ can have positive valuation only if the two are units. It then has valuation divisible by $p$, since it is the only vanishing factor in $x^p+y^p=-z^p$. The splitting group has order dividing $(\deg D)!$, prime to $p$, so divisibility descends. At $p$ the valuations of each ratio are zero by the computation below. Regularity therefore makes the ratio a unit times a $p$th power in $K^+$. Here the real class group has no $p$-torsion by transfer to the cyclotomic field and norm back.

### Computing the unit without knowing the global point

For a nonstandard block with monic polynomial $h$ of degree $m$ define
$$
 B_h(T)=T^{-m/2}(T-1)^m h\big(T/(T-1)\big).
$$
Set
$$
 V(T)=(T+T^{-1}-2)^a(T+T^{-1}-1)^{3b}\prod_j B_{h_j}(T)^{m_j}.
$$
After canceling the cusp powers, the reduction rule for the ratio of $H$ values is the ratio of $V(T^i)$ and $V(T^l)$ at $T=\zeta$, in the ring $\mathbb Z_p[\zeta]/p=\mathbb F_p[T]/(T-1)^{p-1}$. Canceling means factoring out $(\eta_i-2)^a/(\eta_l-2)^a$ first, as it is a known cyclotomic unit.

To see this, the product of $X+TY$ over all six orderings, times $T^{-3}$, is $H_{T+T^{-1}}$ up to a scalar independent of $T$. At unit centers normalize by $Z=-1$ and take the product of the conjugate linear forms in each Frobenius-stable set of disks. Its coefficients are unramified integers by invariance, so reduction modulo the maximal ideal there gives the product modulo $p$. For one block this gives the displayed formula because each factor is $T-(T-1)t$. The pair contributes $T+T^{-1}-1$ per copy after removing $T$. At the three cusps the leading factors in cyclic charts are $T,-1,1-T$ up to sign. In the last chart the error in $1-T$ has valuation at least $p/e-1$ at local ramification index $e$, by the cusp graph. Here $e\le 2a\le d/3$. After dividing by $1-\zeta^i$ the error still has valuation greater than one. For the other two charts the factors are units and their grouped coefficient reductions suffice. Together with the power of $T$ this gives $(\eta_i-2)^a$ up to a scalar. This proves the reduction rule and the assertion on valuations.

Use the real units
$$
 U_j(T)=T^{1-j}(1+T+\cdots+T^{j-1})^2,\qquad 2\le j\le g .
$$
Their values are $(2-\eta_j)/(2-\eta_1)$. In the truncated ring take the logarithmic derivative with respect to $T$, through degree $p-3$ in $T-1$. It vanishes on $p$th powers and constants. The matrix of the odd-indexed coefficients $1,3,\ldots,p-4$ for the $U_j$ is invertible at every prime in the six-row table. Thus the $g-1$ units form a basis of real global units modulo $p$th powers by the unit rank. Moreover the logarithmic derivative detects every class of real global units. [The power-class certificate](power_classes.py) expands each $B_h$ in these coordinates and checks the full derivative equality through degree $p-3$. Equality means the quotient is constant in the truncated ring, since all positive degrees through $p-2$ are units. Substitution of $T^i$ therefore gives the required expansion for the ratios. The standard factors are evaluated directly, using that $\eta_i-1$ is a unit, as follows from $\Phi_6(\zeta^i)=(1+\zeta^{3i})/(1+\zeta^i)$. This determines **every ratio class globally**, including for a proper subset of the residual roots.

## Testing at the second prime

Write $f=\operatorname{ord}_p(q)$. Fix a primitive $p$th root in $\mathbb F_{q^f}$ and write power digits as discrete logarithms to this base after raising to $(q^f-1)/p$. For any two indices where the reduced product is nonzero, the difference of its digits must equal the digit of the known ratio class. This remains true if some other evaluations vanish. The ordered triples can be scaled independently before reduction. Their unordered projective classes form a Frobenius-stable multiset, with repetitions allowed. Every reduced local factor $H_e$ is a nonzero polynomial, since at most one coordinate vanishes. Thus the product can be scaled to a polynomial over the prime field by normalizing its leading coefficient.

### The binary tests

At $p=31,73,89$ take $q=2$. The residue degrees are $f=5,9,11$ respectively. Frobenius carries index $i$ to $\pm2i$ (choose the representative between 1 and $g$) and doubles its digit. Hence for a nonvanishing index the absolute digit is recovered as the difference between the digits at $2i$ and $i$. This is valid even if index one vanishes, by taking the difference of two known ratio classes. The tests need one index per doubling orbit.

The [binary enumeration](binary.py) computes all possible digit vectors for effective divisors of every degree through $k_{\max}=\lfloor d/6\rfloor$. For a closed place of degree $j$ with $p\nmid2^{6j}-1$, coordinatewise $p$th powering identifies the unordered points over $\mathbb F_{2^j}$ with those on the quotient of the line. Indeed an ordering is defined up to projective scaling over $\mathbb F_{2^{6j}}$ since Frobenius over the degree-$j$ field acts by a permutation. Taking the inverse power commutes with scaling and permutations. The line quotient consists of the two centers and the chart $(s,B,C)=(0,u,u)$ with $u\ne0$. Its cubic is $Z^3+uZ-u$. If $m$ is the inverse exponent, compute the sum of the $m$th powers of the roots and the sum of their inverse $m$th powers by taking traces in this cubic algebra. The product is $u^m$, so multiplying the second sum by it gives the pair sum in characteristic two. The trace of $a+bZ+cZ^2$ is $3a-2uc$. The calculation counts each Frobenius orbit once and checks the counts by summing over divisors of $j$.

For $(p,j)=(73,3),(73,6),(73,9),(89,11)$ the inverse power is unavailable. Enumerate the chart $s=1$ by running over $B$ in $\mathbb F_{2^j}$ and finding every root in $C$ of the Newton sum $N_p(1,B,C)$. The coefficient at $s^i B^j C^k$ for $i+2j+3k=p$ is $(-1)^j p(i+j+k-1)!/(i!j!k!)$ by the generating series $-\log(1-sT+BT^2-CT^3)$. On $s=0$ use the two centers and the mixed chart as before. Keep exactly the orbits of degree $j$. At 73 the three counts are 1, 14 and 647. At 89 the count is 163. At each prime exactly four places, all of degree $f$, lose one doubling orbit of indices each. Since $2f>k_{\max}$, an effective divisor in range can include at most one such incomplete place, once. For that case retain the other three digits and add every possible vector of the remaining degree.

For each closed place multiply its conjugate cubic polynomials $H_e$ before evaluation. Add the resulting vectors in increasing degree, allowing each place to occur repeatedly. At 31 the sets of full signatures in degrees one through three have sizes $3,7,15$. At 73 the corresponding sizes are $3,7,14,28,56,113,227,455,1480,3530$. At 89 the sets through degree ten have sizes $2^{j+1}-1$, then $4064,8098,16165$ in degrees eleven through thirteen. None of the 11 patterns at 31, 150 patterns at 73 or 60 patterns at 89 survives, including the incomplete cases.

### Interpolation at a split prime

At the three remaining primes put $k=\lfloor d/6\rfloor$. Pad smaller quotient divisors to degree $k$ by copies of the standard sixth-root orbit. Each such padding adds the known factor $(e-1)^3$ both to the local prediction and the actual polynomial. Thus it is sufficient to test all top-degree patterns, retaining at least one nonstandard block.

Write $h=(q-1)/p$ and let $v_i$ be the predicted power digit relative to index one. Since $h$ is prime to $p$, choose $a_i=\zeta^{v_i/h}$ in $\mathbb F_q$. Up to a common scalar, every nonzero evaluation of $H$ must be in $a_i\mu_h$. In fact choose any nonzero evaluation to fix the common scale. This works when index one itself is zero because the comparisons use only differences. Let $Z$ be the set of indices where $H$ vanishes. Each index in $Z$ requires a triple with one coordinate zero, by the Fermat equation and the factorization at the roots of unity. Such a triple contributes a linear polynomial with nonzero leading coefficient, and can account for just one distinct zero. Every triple with no zero coordinate contributes degree three. Consequently $|Z|\le k$, $\deg H\le3k-2|Z|$, and $\deg H\equiv 3k\bmod2$.

For each subset $Z$ through this size, divide out $L(e)=\prod_{i\in Z}(e-\eta_i)$. The remaining polynomial has degree at most $3(k-|Z|)$. Set $c=3(k-|Z|)+1$. The values at the first $c$ remaining positions determine the entire polynomial. Normalize the first to $a_i$ and run through the possible multipliers at the others. For larger searches the [C++ enumeration](split.cpp) also uses the next three positions as variables. It splits the variables into two sets and joins on three linear equations from Lagrange interpolation. Explicitly, at another position $x$ the coefficient of the value at $y$ among the $c$ positions $S$ is
$$
 \frac{L(x)\prod_{t\in S}(x-t)}
 {L(y)(x-y)\prod_{t\in S\setminus\{y\}}(y-t)} .
$$
The three equations subtract the assigned value from this interpolation. Storing all left-hand sums in lists and joining against their negatives on the right retains every solution. Test the remaining positions directly.

| $p$ | $q$ | $h$ | $k$ | Patterns before and after padding | Interpolants | Wrong parity |
|---:|---:|---:|---:|---:|---:|---:|
| 41 | 83 | 2 | 5 | 12, 6 | 0 | 0 |
| 43 | 173 | 4 | 5 | 110, 54 | 363 | 2 |
| 53 | 107 | 2 | 7 | 85, 29 | 10 | 0 |

After deleting the wrong parities all remaining polynomials have degree $3k$. Thus every root must occur in a triple
$$
 X=-\frac{x^2+y^2}{xy},\qquad Y=-\frac{y^2+z^2}{yz},\qquad Z=-\frac{z^2+x^2}{zx}
$$
of roots of the same polynomial, satisfying $X^2+Y^2+Z^2+XYZ=4$. For a root $X$ in its finite field, reduce $H(Z)$ modulo $Z^2+XYZ+X^2+Y^2-4$ to $A(Y)+B(Y)Z$, performing the coefficient operations modulo $H(Y)$. Such a triple forces a common root of $H(Y)$ and
$$
 A^2-XYAB+(X^2+Y^2-4)B^2.
$$
Every candidate fails this gcd test for at least one irreducible factor of $H$. The [Lean proof](TripleRoots.lean) verifies the identity, the Horner step and the norm implication.

The [driver](split.py) reconstructs the full polynomials from the vectors independently and checks all the evaluations. As positive controls it requires the recovery of $(e-1)^{3k}$ and $(e-\eta_1)(e-1)^{3(k-1)}$ from suitable inputs. The second is the signature of a cusp and $k-1$ copies of the sixth-root orbit. It also checks the triple test on the first polynomial.

## Reproduction and scope

Use Python with python-flint and a C++17 compiler on the path. In this folder run

```sh
python certificate.py
python permutations.py
python binary.py
python split.py
```

The two local programs import [power_classes.py](power_classes.py). The split-prime driver builds its executable in a temporary directory. For the Lean identities use `lake env lean ../../fermat-minimum-degree/exponent-logarithms/TripleRoots.lean` from `notes/uniform-fermat/lean`, together with the [first-digit checks](README.md#verification-and-limits). These checks cover parts of the argument. The analytic and global proofs, and the identification of these matrices and searches with the geometric tests, require independent review. For other primes the symmetry tests, sizes of residual orbits and feasibility of the second-prime test can all change.
