# An extra evaluation and a powered ratio test at 47

**Computer-assisted proof draft.** The proposed exact value is $D(47)=42$. At 47 the two nonstandard residue orbits have sizes 6 and 36. The [five-point theorem](README.md) and [permutation argument](permutation-descent.md) give the following reduction without any rank or height hypothesis. Every non-torsion point of degree through 41 must be a full permutation fiber over a quotient point of degree at most six, and at least one nonstandard orbit must occur in its specialization. This note excludes those fibers. As before, the upper bound is given by the residual section on the distinguished line.

## Two finite fields

Pad to quotient degree six with copies of the sixth-root orbit. In the notation of the [power-class calculation](permutation-descent.md#computing-the-unit-without-knowing-the-global-point), the number of patterns including smaller degrees is 57. The binary calculation has residue degree 23, so it uses the inverse-power parametrization at every degree through six. The numbers of possible complete signatures in degrees one through six are $2,4,7,13,23,33$. There are 22 compatible patterns, of which **15** have degree six. Any smaller example could be padded to one of these 15.

Use the split prime $q=283=6p+1$ with $p=47$. Add the evaluation $\eta_0=2$ to the 23 arguments $\eta_i$. For the polynomial $H$ attached to the divisor there is an exact identity
$$
 H(2)\prod_{i=1}^{23}H(\eta_i)^2
   =\left(\prod_{\text{triples}}(xyz)^2\right)^p .
$$
Indeed include every $p$th root of unity in the pair factorization, and use $x^p+y^p=-z^p$ for each pair. Both sides have the same weight in each triple.

### The line and the extra digit

In fact no separate irreducibility assumption on the line is needed. Use the ratios directly. Relative to $H(\eta_1)$ the product identity says that the class at $2$ times the squares of the 23 relative classes is trivial modulo $p$th powers. To see this over the ground field even with arbitrary representatives, divide the two sides by $H(\eta_1)^p$. The $p$th root on the right is the product of the ratios $(xyz)^2/H_{\eta_1}(x,y,z)$, of weight zero and symmetric, hence in the real cyclotomic field. All entries are nonzero in characteristic zero. The predicted digit at position zero is therefore $-2\sum_{i=1}^{23}v_i\bmod47$ when $v_1=0$. All differences of these predictions remain valid on nonzero evaluations at 283, even if other evaluations vanish.

A triple contributing degree one to $H$ has one coordinate zero and thus vanishes at exactly one of the 24 positions, since the ratio of the other two coordinates is the negative of a $47$th root of unity. A triple contributing degree three vanishes at none. If the zero set has size $t$, remove one of the corresponding linear factors per position. Write $L$ for their monic product. Then $R=H/L$ has degree at most $m=3(6-t)$ and congruent to $m$ modulo two. For $t=0$ it has degree exactly 18. Whenever the degree is exactly $m$, the remaining $6-t$ triples all have nonzero coordinates. Distinctness of the factors is not assumed.

## Finding interpolants

For each zero set divide the prescribed representatives of the nonzero values by $L$ there. Up to common scale the possible values of $R$ at each remaining position are the resulting representative times an arbitrary sixth root of unity. Use the first $m+1$ values for interpolation and check all others. For $t\ge4$ fix the first multiplier to one and enumerate the others directly.

For $0\le t\le3$ put $h=5-t$. Take the first $m+1+h$ positions, with $h$ homogeneous linear checks equating the last $h$ values to their Lagrange predictions from the first $m+1$. Split the variables into two nearly equal teams. Sum each team's contribution to those $h$ checks, with the sign reversed for the second team. The two vectors must be equal. The first coordinate of this common vector can be taken up to multiplication by a sixth root of unity since the system is homogeneous. Include zero and the least residue in each orbit of nonzero scalars. To produce all sums with a given first coordinate, subdivide each team in two, enumerate those parts and match complementary first coordinates. The second coordinate indexes lists. Match the remaining coordinates exactly, with a hash table retaining all collisions. This method permits duplicate matches when the first coordinate is zero. Every match is tested against the full set of nonvanishing evaluations.

## A polynomial relation from the powered line

Let $D_0(T)=2$, $D_1(T)=T$ and $D_{n+2}(T)=T D_{n+1}(T)-D_n(T)$. Put
$$
 V=D_p(T)-2,\qquad U=(D_p(T)-1)^3 .
$$
For every triple with $x^p+y^p+z^p=0$, writing $B=x^p y^p+y^p z^p+z^p x^p$ and $C=x^py^pz^p$, we have
$$
 H_T(x,y,z) \ \mid\ H_{D_p(T)}(x^p,y^p,z^p)= B^3 V+C^2 U .
$$
In fact $x^2+Txy+y^2$ divides $x^{2p}+D_p(T)x^p y^p+y^{2p}$ by the Dickson recurrence. Multiply these divisibilities over the three pairs. The sum-zero condition on the powered triple gives the right side by the symmetric identity. [Lean checks the divisibility in an arbitrary commutative ring](PoweredRatios.lean), so it can be applied in a polynomial ring without a separability assumption.

When $\deg R=m=3k>0$, the product of the $k$ right sides is a nontrivial linear combination of $U^iV^{k-i}$ for $0\le i\le k$, since the coefficient of $U^k$ is nonzero. The $k+1$ vectors of their remainders modulo $R$ must therefore be dependent. This test works over $\mathbb F_{283}$ even if the individual triples are defined over an extension, by invariance of matrix rank under field extension.

## Verification

Run `python split47.py` with python-flint and a C++17 compiler. The [driver](split47.py) computes the patterns and calls the [finite search](split47.cpp). It first tests a known product for each zero count $0,\ldots,6$, formed from $t$ cusp factors and $6-t$ sixth-root factors. All seven controls are recovered up to scalar. Pass `--controls-only` for the short run. For the full run the following are counts of matches after all value constraints, before checking degree and the powered relation. Repeated matches are included.

| Zero count | Matches | Surviving polynomials |
|---:|---:|---:|
| 0 | 6,638,353 | 0 |
| 1 | 351 | 0 |
| 2 through 6 | 0 | 0 |

The program reports any candidate of allowed degree below $m$ when $t>0$, conservatively leaving it untested by the powered relation. None occurred. For each of the 15 patterns the test covers all $\binom{24}t$ choices of vanishing positions. The searches can also be split by zero count using the inclusive lower and upper arguments of the C++ executable on the input from `python split47.py --write-input /tmp/47.in`. The combined run was checked in three groups, zero, one and two through six. The kernel checks in `PoweredRatios.lean` run in the same pinned environment as [FirstDigit.lean](README.md#verification-and-limits). They do not formalize the finite enumeration or the arithmetic-geometric reductions.
