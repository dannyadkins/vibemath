# Full permutation symmetry at bounded irregularity

**Research draft.** Let $p\ge11$ be prime. Fix any integer $r\ge0$. For all sufficiently large $p$ with at most $r$ irregular pairs, every rational effective divisor of degree at most $p-1$ on
$$
                               X^p+Y^p+Z^p=0
$$
has noncuspidal multiplicities in reduction at $p$ invariant under all six coordinate permutations.

The argument gives no useful threshold as a function of $r$. For $r\le2$ use the [separate result covering every prime](two-dilations.md). This is a step toward the exact minimum problem. It does not control the weights on different orbits or lift the divisors back to characteristic zero. The arithmetic input, the [sparse logarithm lemma](sparse-logs.md), the [sequence theorem](binomial-rank.md) and the reasoning here require independent review.

## Reduction to a sequence

Use the [character test](irregular-index.md) and put
$$
 I=\{a:3\le a\le p-2,\ a\text{ odd},\ p\mid\operatorname{num}B_{p-a}\}.
$$
Suppose there is a sequence of failures with $p\to\infty$, $|I|\le r$. By the [alternating projection bound](sparse-logs.md#consequence-for-the-alternating-sum) the alternating sum vanishes for all sufficiently large members. Drop the remaining finite initial segment. Choose a failing full chart. Its nonzero signed numerator has the form
$$
                      U=\sum_{a\in I} x_a (G_a-G_1).
$$
For $n=p-2$ consider
$$
             \mathcal S V=V(z)-z^n V(1/z)-(1-z)^n V(1/(1-z)).
$$
We have $\mathcal S U=0$ by vanishing of the alternating sum, and $\mathcal S G_1=0$ by the [formula for $G_1$](irregular-index.md#comparing-the-three-charts). Thus $\mathcal S(\sum x_a G_a)=0$. Compare coefficients at $z^{k-1}$. For the three terms the coefficients contributed by $G_a$ are $B(i\mapsto i^{-a})(k)$, $e_a(k-1)$ and $k^{-a}$ respectively, by [(88)](irregular-index.md#inverting-the-missing-moments) and the [reversed coefficient calculation](period-shift.md#a-relation-on-an-interval). We obtain
$$
     F(k)=\sum_{a\in S}x_a k^{-a},\qquad
     BF(k)-F(k)=\sum_{a\in S} x_a e_a(k-1),\qquad 1\le k<p,                    \tag{224}
$$
where $S=\{a:x_a\ne0\}$ is nonempty of size at most $r$. In particular there is no harmonic term or loss at the high end. Here $B$ is the signed binomial transform of [the sequence theorem](binomial-rank.md).

We will contradict (224) using only the size, parity, lower bound $a\ge3$ and property
$$
                              p-\max S\longrightarrow\infty .
$$
Indeed each fixed positive even Bernoulli number is nonzero and thus has only finitely many numerator prime divisors. Equivalently one can see nonvanishing from the recursion for $x\cot x$, whose nonconstant even coefficients are all negative.

## The characteristic-zero limits

Pass to subsequences with fixed $|S|$, with exponents labeled in increasing order. For clarity, taking limits of residue field elements below means the following algebraic procedure. Given countably many sequences of elements of $\mathbb F_p$, pass to a diagonal subsequence on which every integral polynomial in finitely many of them is either eventually zero or eventually nonzero. Use the subring they generate in the product of residue fields modulo eventual equality. It is a domain, since the product of two eventually nonzero sequences is eventually nonzero. Its fraction field is countable of characteristic zero. We may also embed it in $\mathbb C$ by mapping a transcendence basis to algebraically independent complex numbers and extending over the algebraic part. Each use of this procedure includes all the indicated sequences simultaneously. Statements that fail infinitely often can first be made to fail throughout a subsequence.

For each fixed $k$ we can take the limit of $F(k)$ after any common nonzero rescaling of the weights. Its multiplicative translates span dimension at most $r$ since each fixed minor of size $r+1$ of $(F(ij))$ vanishes for large $p$. For (215) over the finite fields themselves one can extend $k^{-a}$ by zero on multiples of $p$, giving the same dimension bound on sequences of all positive integers.

Suppose the least exponent $a=\min S$ stays bounded along a subsequence. Pass further so each bounded exponent is fixed and each other exponent tends to infinity. Normalize $x_a=1$. In (224) for fixed $k$, all terms on the right with exponents tending to infinity vanish since $e_j(k-1)=0$ for $j\ge k$. The resulting limit satisfies (214) with a nonzero forcing coefficient at $a\ge3$. This contradicts the [inhomogeneous assertion](binomial-rank.md#specialization-and-the-inhomogeneous-assertion). Hence $a\to\infty$.

We claim that for every fixed $k$, $F(k)=F(1)$ eventually. Otherwise take limits on a subsequence of failures, preserving the nonzero difference. The limit satisfies $BF=F$. On the residue sequences the polynomial $\prod_{b\in S}(X-6^{-b})$ kills the operator $U_6$ on $F$. Its coefficients also have limits, and its constant coefficient remains nonzero. The limit operator is therefore invertible on the span of all translates, by commutation. The [constant conclusion](binomial-rank.md#poles-and-the-condition-at-6) gives a contradiction.

## A moving first index

Write $f(k)=F(k)-F(1)$ for positive $k$. The subtracted constant solves the homogeneous equation. The rank of the multiplicative translates of $f$ is at most $t=r+1$. Choose the even period $M$ for this $t$ in the [bounded interval argument](binomial-rank.md#recovering-a-term-from-a-bounded-interval). As just proved $f$ is zero through $M$ for large $p$. In (224) the right side vanishes through $a$. Induction with (216) therefore gives
$$
                       f(k)=0\qquad (1\le k\le a-M).                           \tag{225}
$$
We can use all these windows since $a<p$ and the fixed matrices are invertible for sufficiently large $p$.

Pass to a subsequence on which $a$ has fixed eventual residues at every fixed modulus. For each fixed integer $h$ the index $a+h$ eventually lies in $[1,p-1]$. If $a+h$ is eventually divisible by a fixed product of $t$ primes, then
$$
                                f(a+h)=0
$$
eventually. In fact every proper argument in (215) is at most $(a+h)/2\le a-M$ for large $a$. This vanishing needs no control of the coefficients of (215). It applies on all good classes of $h$ shifted by the residue of $a$, and for each prime $q$ on one class of $h$ modulo $q^t$, by taking all $t$ primes equal to $q$.

Again normalize $x_a=1$. Take limits
$$
       \alpha=\lim a,\qquad y_h=\lim a!\, f(a+h),\qquad
       Y(z)=\sum_{h\ge-M} y_h z^h .
$$
Here $\alpha$ is the limit of residue field elements, not a real limit. It is **not an integer** since both $a$ and $p-a$ tend to infinity. For $b\in S$ make each offset $b-a$ either fixed or tending to infinity. Set
$$
        P(X)=\sum_{b-a\ {\rm fixed}}
                  \left(\lim x_b a!/b!\right) X^{b-a}.
$$
This is a polynomial with $P(0)=1$. Take a complex embedding of the resulting field.

Put $L(z)=-\log(1-z)$ and $g(z)=z/(z-1)$. We get an exact formal Laurent series identity
$$
     (1-z)^{-\alpha-1}Y(g(z))-Y(z)
       =\frac{z}{1-z}\left(\frac{L(z)}z\right)^\alpha P(L(z))=:R(z).          \tag{226}
$$
To see this, put $A(z)=\sum_{k=1}^{p-1}f(k)z^k$. Before taking limits, the ordinary generating function of the left side of (224) equals
$$
                 -\frac{A(g(z))}{1-z}-A(z)\pmod {z^p}
$$
by summing the binomial coefficients. On the right the series for $e_b(k-1)$ is $z L(z)^b/((1-z)b!)$, by differentiating the coefficient identity in [(205)](sparse-logs.md#a-sparse-identity) or expanding $(1-z)^{-1-T}$. Multiply by $a! z^{-a}$. Oddness of $a$ gives the plus sign in (226). By (225) there is a common lower bound on the powers, while $p-a$ tends to infinity. A coefficient at fixed offset uses only fixed-length binomial expansions, including in $(L/z)^a$, and only bounded offsets of $b$. Thus passing to the limit is valid coefficient by coefficient.

## Analytic contradiction at the moving index

The series $Y$ is supported on fewer than $M/8$ classes modulo $M$. It also vanishes on one class modulo $q^t$ for each prime $q$, by the argument following (225). First we show $Y$ has positive outer radius of convergence.

Define nonzero factors $c_0=1$, $c_{h+1}=(\alpha+h+1)c_h$ for all integral $h$ in both directions. Put $E(x)=\sum_{h\ge-M} y_h x^h/c_h$. On dividing each coefficient of (226) at $z^m$ by $c_m$, we obtain
$$
              e^x E(-x)-E(x)=\sum_{m\ge1}[z^m]R(z)\,x^m/c_m .
$$
In fact for $h\le m$ the multiplier in the first term is $(-1)^h c_m/(c_h(m-h)!)$ before division. The right side is entire of finite exponential type since $R$ is analytic near zero and $|c_m|/m!$ and its reciprocal grow at most polynomially by the product formula for $c_m$.

Remove the finitely many negative powers of $E$ and transfer their contribution to the right. The resulting forcing is entire of finite exponential type, since its principal part cancels by the formal identity. Apply [the rotation argument](binomial-rank.md#a-rotation-argument-for-exponential-generating-functions) to the remaining power series with $\epsilon=-1$, taking its support classes as bad, so $G=0$. All needed shifted projections modulo $q^t$ vanish. Thus the remaining series is entire and by (218) has finite exponential type. By Cauchy's estimate at radius $m$ and the bound on $c_m$, the $y_m$ grow at most exponentially. This proves the asserted positive radius.

In fact $Y$ has no singularities at finite nonzero arguments. Otherwise let $s>0$ be its finite outer radius. At every point $z$ of the circle $|z|=s$ in the open left half-plane one has $|g(z)|<s$. Thus (226) gives continuation there, since the right side is analytic on the slit plane $\mathbb C\setminus[1,\infty)$. To verify the branch choice, use
$$
                        L(z)/z=\int_0^1\frac{dt}{1-tz}.
$$
It has imaginary part of the same sign as $\Im z$ off the real axis and is positive on the real axis below one. The identity continues along every radial segment in the left half-plane.

For **any** point of that circle choose as many consecutive rotations by $M$th roots of unity into the left half-plane as there are support classes. The corresponding rotated values determine the series in the separate classes by an invertible Vandermonde matrix, just as in the rotation argument. Continuing these values across a neighborhood continues $Y$ across the original point. This works on the whole circle, contradicting the radius. Thus $Y$ is holomorphic off zero with at most a pole at zero.

Equation (226) now holds throughout the slit plane away from zero. As $|z|\to\infty$ there, $g(z)\to1$ and $Y(g(z))$ is bounded. The chosen arguments of $1-z$ and $L(z)/z$ are bounded in absolute value by $\pi$, and $|L(z)|$ is comparable to $\log |z|$ uniformly. Hence (226) bounds $Y(z)$ by a fixed polynomial in $|z|$ for large $|z|$, uniformly up to both sides of the cut and therefore on the cut by continuity. It follows by Cauchy's estimates that $Y$ is a Laurent polynomial.

But along the negative real axis, with $u>0$, (226) reads
$$
 Y(-u)=(1+u)^{-\alpha-1}Y\!\left(\frac{u}{1+u}\right)
       +\frac{u}{1+u}\left(\frac{\log(1+u)}u\right)^\alpha
                                        P(-\log(1+u)).
$$
The first term is little-oh of the second at infinity since $P\ne0$. Thus for every real $\lambda>0$ the ratio $Y(-\lambda u)/Y(-u)$ tends to $\lambda^{-\alpha}$. A nonzero Laurent polynomial gives $\lambda^d$ for an integer $d$, its highest exponent. Differentiating the equality in $\lambda$ at one would give $\alpha=-d$, impossible. This contradiction finishes the proof.

## A terminating procedure for the threshold

The threshold in this argument is computable, although the procedure below is impractical. In fact we can dispense with the Bernoulli condition **once (224) is given**. If $a=\min S$ and $p-a$ stays bounded, then $F$ is a polynomial of bounded degree $p-1-a$ on $1,\ldots,p-1$, with no constant term. On $p-1-a<k\le a$, the binomial transform is zero by finite differences and the right side of (224) is zero. There are more zeros than the degree for large $p$. This is impossible since $F$ has a nonzero leading coefficient.

Here are explicit finite searches. Work with $r\ge1$ and fix $t=r+1$ and the period $M$ as above. At each stage use systems over $\mathbb Q$ with inequations encoded by inverse variables. Test emptiness over an algebraic closure by the unit ideal test. For an empty system record an expression of one in the ideal, clearing denominators to identify a finite list of excluded primes. Such an expression can also be found by linear algebra with increasing degree bounds. All systems at a single horizon form a finite list.

1. First find a horizon $H>M$ at which the following **moving-index** systems are all empty. Use $\alpha$ avoiding the integers from $-H$ to $H$, a polynomial $P$ supported on at most $r$ exponents in $[0,H]$ with $P(0)=1$, and $Y$ supported in $[-M,H]$. Impose (226) through degree $H$, including the negative degrees. These are polynomial equations since all variable powers are expansions about one with fixed finite truncations. Enumerate a residue $A$ modulo the product of $q^t$ for primes $q\le H$. Impose $y_h=0$ whenever $A+h$ is divisible by any product of $t$ such primes with repetitions allowed. If solutions existed for arbitrarily large horizons, stabilize residues at every fixed modulus and take a diagonal characteristic-zero field limit as above. At most $r$ coefficients of $P$ survive, the exponent is not an integer, and the support conditions and (226) persist. This contradicts the analytic argument. Thus the search terminates.
2. With this $H$ choose $D>H+2M+2$. Find a horizon $K>D$ at which all the following **initial** systems are empty. Use $r$ nonvanishing completely multiplicative functions through $K$, specified by values and inverses at primes up to $K$, with arbitrary scalar weights. For each of at most $r$ distinct odd positions $3\le b\le K$, label a different one of the functions by $b$ and prescribe its values to be $j^{-b}$, with nonzero weight. Other functions are free. Call their combined sum $F$. Impose (224) through $K$, using only the labeled positions on the right. Require either a label at most $D$ or $F(k)\ne F(1)$ at some $1\le k\le M$. Enumerate the choices. If such solutions existed for arbitrarily large $K$, stabilize the bounded labels and the indicated alternative and take a diagonal limit. Each limiting multiplicative function has nonzero value at 6. A surviving label contradicts the inhomogeneous assertion, and in its absence the limit is constant by the homogeneous theorem. This proves termination.
3. Take $p$ above all excluded primes for both searches, above $2K+2H+4M$ and above the prime divisors needed for (216). Any (224) would supply initial data at the second horizon by labeling all positions at most $K$ and padding with zero-weight functions. Therefore $a>D$ and (225) follows. Also $p-a>H$ by the finite-difference argument above. The actual residue of $a$ supplies $A$ in the first search. The prescribed zero coefficients through offset $H$ follow from $(a+H)/2\le a-M$, and the truncated (226) follows exactly as in the limit argument. Use the finite weights $x_b a!/b!$ for offsets through $H$, and discard larger offsets. This contradicts emptiness of the moving-index systems.

For the permutation conclusion include also the explicit threshold in [the alternating calculation](sparse-logs.md#consequence-for-the-alternating-sum), taking a maximum over the possible positive irregularities through $r$. No practical value for the resulting general threshold is claimed.

## Checks

Run `python binomial_rank.py` with python-flint and assertions enabled. The [offset test](binomial_rank.py) compares the direct binomial sum to the change of variable and the factorial normalization at 33,156 coefficients over primes from 17 through 127. It also checks the elementary symmetric coefficients against the logarithm expansion at offsets zero, two and four. See the [sequence checks](binomial-rank.md#checks) for the other calculations and [Lean lemmas](BinomialRank.lean). The general results are proof drafts. No horizon search is needed for their proofs, and the two threshold searches have not been run.
