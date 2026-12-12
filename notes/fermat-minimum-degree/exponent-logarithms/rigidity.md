# From reduction to equality of divisors through degree p − 2

**Research draft.** A single one of the three quotient equations, at all its parameters, can distinguish a divisor from a known rational lift even at the double roots of the reduced line. This gives a method to classify *all* the low-degree points, including those of degree equal to or slightly greater than the proposed minimum. The arithmetic and analytic steps in this argument need independent review.

Use $p\ge11$ prime, $P=p-1=2g$ and $X^p+Y^p+Z^p=0$. Work at a fixed embedding into $\overline{\mathbb Q}_p$, reducing conjugates with multiplicities. The cusps in reduction are the three points having a zero coordinate on $X+Y+Z=0$. Call their rational lifts with the same zero coordinate the cusp centers. The other reductions have the form $(x,1-x,-1)$ with $x\ne0,1$. By the [finite logarithm calculation](../cyclotomic-reduction/exponent-orbits.md#why-the-logarithmic-derivative-has-few-enough-poles) they satisfy
$$
                         \ell(x)=\sum_{j=1}^{p-1}x^j/j=0.
$$
The standard pair consists of the two roots of $x^2-x+1=0$ in this chart, lifted by the same equation to characteristic zero. We call all reductions away from the cusps and this pair nonstandard.

## Uniqueness lemma

Suppose the [first three logarithm conditions (1)](README.md#the-three-linear-constraints) hold on every cyclic quotient, in particular giving the middle equation $W_0=0$ of [(21)](poles.md#a-binomial-identity) for every parameter $u\in\mathbb F_p\setminus\{0,1\}$. Let $D,D_0$ be two rational effective divisors of the same degree $d\le p-2$ and with the same reduction. Suppose

* $d\le p-3$ or at least one point reduces to a cusp,
* $D_0$ has only cusp centers above the cusps,
* the common multiplicity at each noncuspidal reduction $x$ is at most $g$ for $x\in\mathbb F_p$, and at most one for $x\notin\mathbb F_p$.

Then $D=D_0$.

### The first differing digit

Move a largest cusp cluster to $Z=0$. Write $A$ for its size, $B,C$ for the others. For the noncuspidal reductions choose [unramified centers](plane.md#the-local-classes) $(x_0,y_0,-1)$ on the Fermat curve with reductions $(x,1-x,-1)$. Indeed for $x_0=[x]$ Teichmüller,
$$
                   1-x_0^p\equiv (1-x_0)^p\equiv[1-x]^p\pmod{p^2}.
$$
The first congruence uses $\ell(x)=0$ and the second follows by binomial expansion. Divide out the right side and use the principal $p$th root. These choices respect Frobenius. They are auxiliary centers for integration and need not be points of $D_0$.

Use the parameter $z=(-X/Z)/x_0-1$ at such a center, and the vanishing coordinate in the cyclic chart at a cusp center. The ramification index for each point is at most $d$, also after the unramified base change. Its coordinates therefore differ from the center's by quantities of valuation greater than $1/P$ for $v_p(p)=1$. All points lie on the [single analytic graph](README.md#a-single-system-for-all-conjugates) in this range. For example at a noncuspidal center, putting $-Y/Z=y_0(1+v)$ gives
$$
              (1+v)^p-1=\lambda((1+z)^p-1),\qquad \lambda=-x_0^p/y_0^p .
$$
Scaling both variables by a uniformizer of valuation $1/P$ makes the inverse series integral as there. Thus the parameters determine the points. On each such disk we may compute the logarithm of the degree-zero difference by integration from the auxiliary center, with its contributions canceling.

For a cluster of size $s$ put $Q(T)=\prod_{i=1}^s(1-z_iT)$ and $S_l=\sum_i z_i^l$ for $D$, and use superscript $0$ for $D_0$. The coefficients are in the unramified center field by Galois invariance. All nonconstant coefficients are divisible by $p$. Write $\Delta$ for subtraction of the two data sets. If $D\ne D_0$, take $n$ to be the minimum valuation of a nonzero coefficient of any $\Delta Q$. It is a positive integer. Then
$$
 v_p(\Delta S_l)\ge n-1+\lceil l/s\rceil,\qquad
 \Delta S_l\equiv-l[T^l]\Delta Q\pmod {p^{n+1}}.                 \tag{108}
$$
In the series $-TQ'/Q$ each monomial of weight $l$ has at least $\lceil l/s\rceil$ factors. Telescope the difference of the products. One difference has valuation at least $n$, and all other factors have valuation at least one. Only the linear term can contribute to the congruence. At cusps $Q^0=1$ so the stronger bound $n\lceil l/s\rceil$ holds.

Apply the [integral computation](README.md#at-a-cusp) to the pushforward of $D-D_0$ at each quotient. Here are the precision details with these new bounds.

* For a cusp, (2) and (3) there hold up through $s=p-2$. For $j\ge p-1$ use $s(j+v_p(j!)+1)\le sj+j+s<sj+2j\le pj$. The gap grows at least linearly for fixed $s$. For $1\le j<p-1$ the loss is $j$ and a contribution requires $n=1$. If $m$ is the largest index attaining valuation one in the cluster, a correction requires $a+pj\le(j+1)m$. Thus $m>g$, so it is at the largest cusp. Its polynomial degree in $W_0$ is at most $a-1+j<m-1$ because $m\le p-2$. Indeed in the cyclic chart the extra factor is a power of the next index, linear in $u$ at fixed $a$. The uncorrected column of degree $m-1$ has nonzero coefficient.
* At a noncuspidal center use the [coefficient estimate](README.md#at-a-sixth-root-point) with the new unit $\lambda$. In degree $l-1\ge1$ the loss after integration is at most $\lfloor(l-2)/P\rfloor+v_p(l)$. For $l<p$ there is no loss. For $p\le l<2p$ the loss is at most one and $\lceil l/s\rceil\ge3$. For $l\ge2p$ one has
$$
 s\big(\lfloor(l-2)/P\rfloor+v_p(l)+1\big)< l .
$$
Indeed the three terms are bounded by $l/2,l/4$ and strictly less than $l/4$, respectively, using $2p v_p(l)\le l$ and $s\le g$. The gap grows linearly. Thus all integrals summed over the difference in each disk have valuation at least $n$, and only $1\le l\le s$ contributes modulo $p^{n+1}$ at these centers.

In particular (1) applies. The first digit of the integral is taken after division by $p^n$. At a noncuspidal node $x$ the coefficients pairing with $\Delta S_l/(lp^n)$ are
$$
             x^a(1-x)^{b-p}\binom{a-1-b(x/(1-x))^p}{l-1}.
$$
As in (4), divide the graph equation by $p$ in degrees below $p$ and use truncated logarithms. Here $a,b\ge1$, $q=a+b<p$, $u=a/q$ modulo $p$. Since $a-b(x/(1-x))^p=q(u-x^p)/(1-x)^p$, triangular change to powers yields the columns
$$
                    (u-x^p)^r B_r(x;u),\qquad 0\le r<s,               \tag{109}
$$
in $W_0$, with the sums $B_r$ of [(23)](poles.md#the-five-sets-of-columns). The change has unit diagonal up to nonzero scalars and is independent of $u$. By (108) at least one ordinary column coefficient somewhere is nonzero.

### Removing and restoring the prime-field nodes

Let $N$ count distinct noncuspidal nodes present in $\mathbb F_p$. Temporarily omit these $N$ arguments $u$. On the remaining $p-2-N$ arguments use (23) as a rational function of $u$.

* Outside the prime field the only column is $B_0=(x-x^p)/(u-x)$, with a simple pole.
* At a prime-field node $x$, the column at $r=0$ vanishes on the remaining arguments. At $1\le r<s$ the pole of (109) at $x$ has order exactly $r$. Indeed the denominator of order $2r+1$ from (23) meets $r+1$ factors of $u-x$, with surviving leading coefficient $(2r-1)!![x(1-x)]^r\ne0$. These columns have no other poles, also at infinity.
* The cusp columns [(22)](poles.md#the-five-sets-of-columns) have total pole budget $B+C+\max(A-1,0)$ at $0,1,\infty$, including corrections.

The resulting rational function has total pole order at most
$$
                     d-N-\mathbf1_{A>0}<p-2-N.
$$
It vanishes identically by the number of distinct regular zeros. At each pole descend through the distinct orders. In the correction case the compulsory leading coefficient at $m$ already contradicts the identity. Otherwise all positive orders are eliminated, and the constant from index one at the largest cusp must vanish too.

Only the $r=0$ coefficients for $x$ in the prime field can remain. Restore the omitted arguments. The original sum is defined there and equals
$$
                 B_0(x;u)=(u-x)^{p-1}-1=-\mathbf1_{u=x}.
$$
The omitted equations therefore give the negative identity matrix on the remaining coefficients. This contradicts the existence of any differing digit, proving the lemma.

## Comparing with the distinguished line

Assume the [arithmetic conclusion](arithmetic.md) on nonstandard multiplicities, equality of the two standard-pair counts, and (1) at every parameter. For $d\le p-2$, the nonstandard part of the reduction is empty or coincides with that of the line $X+Y+Z=0$. Indeed after removing any actual cusps the arithmetic test gives proportionality modulo $p$. On a simple block with at least six members, the common multiplicity $a$ satisfies $6a<p$. Thus at any other block, of line multiplicity one or two, the multiplicity is actually $a$ or $2a$. Twice the nonstandard degree of the line exceeds $p-2$ for $p\ge11$ in the respective residue classes, so $a\le1$. Reinserting cusp centers does not change the alternative. Actual points with one coordinate zero other than the centers have degree $p-1$.

Write $H$ for the rational intersection divisor of this line with the Fermat curve after removing the three cusp centers and each member of the standard pair with multiplicity one for $p\equiv5\bmod6$ or two for $p\equiv1\bmod6$. To see these multiplicities, in the chart use
$$
                         (x^p+(1-x)^p-1)/p.
$$
The two sixth roots are roots and the derivative vanishes there exactly when $6\mid p-1$, in which case the second derivative is nonzero. The three cusps are simple by symmetry and the derivative at zero. The reduced polynomial is $-\ell$ with unit leading coefficient. Off $0,1$ the derivative $\ell'(x)=(x-x^p)/(x(1-x))$ vanishes simply exactly in the prime field. Thus each of the five removed roots has the same multiplicity in reduction and in characteristic zero. In particular the reduction of $H$ is entirely nonstandard. Its degree is
$$
                    n_p=\begin{cases}p-5&p\equiv5\pmod6,\\
                                      p-7&p\equiv1\pmod6.\end{cases}
$$

For a given $D$ take $D_0$ to contain $H$ exactly in the second alternative. Add to it the three cusp centers and the two characteristic-zero members of the standard pair with their required counts. This divisor is rational. If there are no cusp reductions the common degree is even, hence at most $p-3$. Each nonstandard node outside the prime field is simple, and the prime-field ones are double. The common count $h_0$ at each member of the standard pair is at most $g-1$, and at most one in the nonsplit case if $H$ occurs.

Consequently the uniqueness lemma proves $D=D_0$ in all the following cases.

1. $p\equiv1\bmod6$.
2. There is at least one nonstandard reduction.
3. $h_0\le1$.

It also shows that $H$ is **a single closed point** under the arithmetic hypotheses. Indeed any nonempty rational subdivisor already has all its nonstandard reductions, so has degree at least $n_p$. Neither that irreducibility argument nor case 2 requires any matrix test on the nonsplit standard pair. A torus point on the line whose two normalized coordinates are roots of unity belongs to the standard pair by taking complex absolute values. Thus $H$ supplies a point of degree $n_p$ with a coordinate of infinite multiplicative order.

## Enlarging the nonsplit tests

The outstanding case has $p\equiv5\bmod6$, $h_0\ge2$ and empty nonstandard part. The comparison divisor uses only cusp centers and the standard pair. Thus the digit computation above applies also to this $h_0$ in all three equations $W_{-1},W_0,W_1$, since only the simple-pole argument required small multiplicity outside the prime field. Use the [direct calculation](direct.md) with the following dimensions.

* When $A\le g$, allow $g$ terms at each cusp and $h=g-1$ at each member of the pair. In this case no corrections occur. Use the three permutation tests unchanged.
* When $A>g$, put $L=p-2-A\le g-2$. Since $2h_0\le L$ and $h_0\ge2$, both other cusp counts are at most $L-4$. Use the two reflection tests with weights $u(1-u)(2u-1)^i$ for $0\le i<L$. This kills the largest cusp since $A-1+2+i\le p-2$, including every correction. Introduce a remaining cusp column of index $a$ at cost $a+4$ and the pair column of index $s$ at cost $2s+2$. Check the prefixes at every cost through $g-2$, with tests of the appropriate parity and $i$ strictly below the cost. If both signs succeed, only the largest cusp remains, and the same polynomial argument with $W_0$ as above excludes that case.

These are sufficient independence tests, allowing more coefficients than the geometry requires. For instance the prefix at cost $L$ has $\max(0,L-4)+\lfloor L/2\rfloor$ unknowns for each sign. In all admissible large-cusp cases $L\ge4$. The checks also include $L=2,3$.

When the tests pass along with the arithmetic hypotheses, every rational effective divisor of degree at most $p-2$ equals its comparison divisor. The only closed points in this range are the three cusp centers, the standard pair as a single point of degree two, and $H$ as a single point of degree $n_p$. This proves the asserted minimum at that exponent in the same proof draft.

## Verification

[LiftRigidity.lean](LiftRigidity.lean) checks the telescoping divisibility for a Newton monomial, its weight bound, both tail inequalities, the pole count, the enlarged large-cusp budget, the degree alternatives and the omitted-argument matrix. [Poles.lean](Poles.lean) and [Direct.lean](Direct.lean) cover polynomial elimination and reduction to permutation tests. The arithmetic inputs, connection to the local analytic integrals and actual matrix entries and ranks are outside Lean. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/LiftRigidity.lean` from `notes/uniform-fermat/lean`.

Use [the same exact product bounds and rank algorithm](direct.md#exact-arithmetic-and-replays) as before. On macOS with python-flint and assertions enabled run

```sh
c++ -O3 -std=c++17 -DFULL_RANGE direct.cpp -framework Accelerate -o /tmp/fermat-wide
c++ -O3 -std=c++17 -DFULL_RANGE -DINTEGER_PRODUCTS direct.cpp -o /tmp/fermat-wide-int
export VECLIB_MAXIMUM_THREADS=1
python direct.py --full compare /tmp/fermat-wide /tmp/fermat-wide-int
```

The [comparison](direct.py) independently sums the triples on the enlarged ranges. All 142,410 entries at the fourteen nonsplit primes from 11 through 113 agree with both implementations. The comparison checks the ranks including all prefixes with FLINT. The integer and accelerated builds also agree on the rank records at 293, 503 and 1013.

[The records](wide.txt) use the [direct format](direct.md#recorded-ranks). All three ordinary tests and 1,767,226 parity and cost prefixes succeed over the 493 nonsplit primes from 11 through 7691. The prefix count includes both signs at $2\le L\le g-2$.

```sh
python direct.py --full /tmp/fermat-wide 11 7700 > /tmp/fermat-wide.txt
python direct.py --full audit /tmp/fermat-wide.txt 7700
cmp /tmp/fermat-wide.txt wide.txt
```

## Using the degree p − 1 tests

The [pencil matrices](pencil.md#the-last-nonsplit-matrices) give an alternative sufficient test for this classification. The slope test (110) is unnecessary. Only the standard nonsplit case with $h_0\ge2$ still needs consideration.

* For $h_0=2$ use [the negative moment](pencil.md#the-negative-moment). Each member of the pair costs a simple pole. Each occupied cusp costs its size minus one. Thus the total cost is at most $d-2<p-2$, including the corrections. The identity kills the second column of each member and all cusp indices above one. The middle moment now has at most five columns, with only simple poles or a constant, and forces all remaining coefficients to be zero.
* For $h_0\ge3$ the ordinary matrices allow the extra index at each member of the pair, so full rank implies the required independence. For $A>g$ use $L=P-A$ with $P=p-1$. We have $6\le 2h_0\le L-1$ and $B,C\le L-1-2h_0\le L-7$. The pencil prefix at $L$ includes all these columns. Its tests have $0\le i<L-1$, exactly the previously allowed range. This proves the claim without any assumption on irreducibility of the divisor being tested.

The [additional records](pencil_high.txt) cover the 108 nonsplit primes between 7700 and 9700 with 940,596 prefixes. Use the [pencil build](pencil.md#numerical-and-formal-checks) and run

```sh
python direct.py --pencil /tmp/fermat-pencil 7700 9700 > /tmp/pencil-high.txt
python direct.py --pencil audit /tmp/pencil-high.txt 9700 7700
cmp /tmp/pencil-high.txt pencil_high.txt
```

Together with the [orbit and depth tests](arithmetic.md) this gives the classification through degree $p-2$ at all 1,193 primes from 11 through 9697 and 18 further split primes below 10000. The general case is open.
