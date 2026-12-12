# Points of degree p − 1 and pencils through cusps

**Research draft.** The predicted classification one degree beyond the [low-degree range](rigidity.md) is that every closed point of degree $p-1$ on $X^p+Y^p+Z^p=0$ is cut out by a rational line through a rational cusp, with that cusp removed. This note gives a sufficient test at the exponent prime. An additional polynomial test treats a totally ramified orbit in a single cusp cluster. All the tests succeed at the 779 primes from 11 through 5987, the 227 further split primes below 10000 and the 122 nonsplit primes between 7700 and 10000. For context, [Debarre–Klassen](https://www.math.ens.psl.eu/~debarre/26.pdf#page=1) prove that outside finitely many exceptions the points through this degree on a smooth plane curve of degree at least eight come from rational lines through rational points. Here the proposed result at degree exactly $p-1$ has no exceptions at the indicated exponents. The analytic arguments, descent and calculations need independent verification.

Let $p\ge11$ be prime, $P=p-1=2g$. Assume the following inputs.

1. Permutation symmetry off the cusps through degree $P$ and the arithmetic hypotheses and rank test (104) of [the orbit calculation](arithmetic.md).
2. The [three logarithm conditions (1)](README.md#the-three-linear-constraints) for all quotient parameters.
3. When $p\equiv5\bmod6$, the two [enlarged standard disk tests](#the-last-nonsplit-matrices) below.
4. For $1\le d\le P-1$, the polynomial
$$
                  V_d(M)=\sum_{a=1}^d \binom da a^{d-1} M^a               \tag{110}
$$
has no triple root in $\mathbb F_p\setminus\{0,-1\}$.

Take the degree-$P$ orbit divisor $D$ of a closed point. Actual points with a coordinate zero already have the desired description by the coordinate line. We can assume no such point occurs. Let $C$ be a rational cusp. Write $D_\lambda$ for the intersection of a line through $C$ with the curve, minus $C$. We will also use lines over $\mathbb Q_p$. The class of $D_\lambda$ is always that of $(p-1)C$ since the tangent meets the curve in $pC$. Thus $D-D_\lambda$ gives a rational Jacobian class for every such comparison. If $D=D_\lambda$ for a local line, its distinct conjugates determine the line uniquely, so it descends to $\mathbb Q$. Indeed the space of linear forms killing these algebraic points is defined over $\overline{\mathbb Q}$, one-dimensional, and stable under the absolute Galois group.

## More than one reduction

If there are at least two distinct reductions, every local ramification index is strictly less than $P$. Every inertia orbit maps to one reduction and has size its ramification index. If there are noncuspidal reductions, the least cusp count is **strictly** below $P/3$. These observations extend the [coordinate calculation](full.md#normalizing-a-cusp) and [global unit equations](lifted.md) to this case. The least cluster has $v_\pi(x)>3$ as required there. Every ramification order $r$ in the local series comparison is $<P$, and the degree of the Galois closure is prime to $p$ since it divides $P!$. The multiplicities remain less than $p$. All uses of the smaller degree bound in obtaining the arithmetic rows are therefore preserved.

Write $H$ for the degree $n_p=p-3-2b$ residual intersection in [the line calculation](rigidity.md#comparing-with-the-distinguished-line), with $b=1$ in the nonsplit case and $b=2$ in the split case. The rank and integer arguments still imply that the nonstandard part in reduction is $a$ times that of $H$ for an integer $a\ge0$, using $6a\le P$. The degree bound implies $a=0,1$, except that $p=13$ admits $a=2$. For $p=13$ the six nonstandard roots are simple by the simple-block test.

Compare with $D_0$ consisting of $aH$ and the actual centers at the standard pair and cusps with the required remaining multiplicities. Write $h$ for the common count at the pair and $A\ge B\ge C'$ for the cusp counts, putting the largest at the third cusp. The case $D=D_0$ is impossible for a single degree-$P$ orbit, since this comparison divisor is reducible. Use the [first differing digit](rigidity.md#the-first-differing-digit). All cusp counts are at most $P-1$ and every noncuspidal cluster has size at most $g$, so the precision bounds apply.

### The negative moment

First suppose every noncuspidal cluster outside the prime field has size at most two. This includes every case with $a\ne0$ since $h\le b+1$ then. Use $W_{-1}$ from [(21)](poles.md#the-five-sets-of-columns). For a node $x$ of size $s$ in the torus the order-$r$ column with $0\le r<s$ is $(u-x^p)^rB_{r-1}(x;u)$. At $r=0$ this vanishes on all parameters since $\ell(x)=0$. At a prime-field node the $r=1$ column vanishes too, including at $u=x$.

* At a nonprime-field node the $r=1$ column has a simple pole with nonzero coefficient.
* At a prime-field node temporarily omit $u=x$ if $s\ge3$. The terms with $r\ge3$ have distinct positive pole orders $r-2$. At $r=2$ the column is constant $x(1-x)$ off $x$ and zero at $x$, directly from $B_1$ and the original polynomial sum.
* A cusp of size $s$ contributes at most $\max(s-1,0)$ to total pole order, with distinct positive orders for indices at least two. At the largest cusp the correction terms at index $j$ of the integral have order strictly less than the compulsory highest order, just as for $W_0$.

There is no other pole, by (22)–(24). If $N$ arguments were omitted, the total pole bound is strictly less than $P-1-N$. Indeed relative to the degree $P$ we save one for every occupied cusp and every nonprime-field node, and $\min(s,3)$ at each prime-field torus node. After paying for the $N$ omitted arguments we still save at least two since there are two or more reductions. Hence the rational function vanishes identically. Descending the positive orders rules out corrections and eliminates those orders. Restoring the omitted equations kills each $r=2$ coefficient at the omitted nodes, by its nonzero jump from the constant value.

Only cusp indices one, simple nonprime-field terms and the first two terms at prime-field nodes can remain. Call their total allowed number $d'$ counting these capped cluster sizes. Use $W_0$ as in [the uniqueness lemma](rigidity.md#removing-and-restoring-the-prime-field-nodes). It forces all coefficients to vanish if $d'\le P-2$, or if $d'\le P-1$ with a cusp present. In the absence of cusp reductions the capped count is even by the pair and line alternatives, so only $d'=P$ remains.

Without $H$ there are at most seven surviving terms, less than $P$. For $2H$ at 13 at most six survive. Thus $a=1$. With $d'=P$ all cusp counts are at most one, and $h\le b$. The total number at the cusps is $2+2b-2h\le3$, forcing $h=b$ and exactly two occupied cusps. The comparison divisor is the distinguished line with the third cusp removed.

### Matching a member of the pencil

Take the line through the unoccupied cusp and the unique point of $D$ at one of the other two cusps. This point is defined over $\mathbb Q_p$ by local Galois invariance. The line reduces to the distinguished line. Its residual divisor has the same reduction as $D$. Indeed in homogeneous coordinates eliminate one coordinate using the integral line equation normalized to reduce to $X+Y+Z=0$. The binary form obtained from the Fermat equation has coefficients divisible by $p$ and is unchanged modulo $p^2$ from that of the distinguished line. Divide by $p$ and remove the common cusp factor. The resulting reduction is nonzero with the required multiplicities.

Subtract the common point from $D$ and the new comparison divisor. The degree is now $P-1$, and one cusp cluster remains with size one. The uniqueness proof applies. In detail, the comparison need only be rational over $\mathbb Q_p$ with a globally rational difference class, which holds by the pencil equivalence. The noncentral comparison at a size-one cusp also causes no problem. The difference of the power sums at that cusp has valuation at least $n+l-1$ by (108), so only the ordinary index one survives in the digit. Thus the residual divisor of the new line is $D$.

### The last nonsplit matrices

It remains in the multiple-reduction case to treat $a=0$, $p\equiv5\bmod6$, $h\ge3$. The digit integrals and [direct tests](direct.md) work as in the [enlargement through degree $p-2$](rigidity.md#enlarging-the-nonsplit-tests), with the following changes.

* If $A\le g$, allow $g$ columns at each of the five centers. The highest $B_e$ needed has $e=g$, computed by the binomial sum itself. No pole formula at that index is needed. Use the three permutation tests.
* If $A>g$, set $L=P-A\le g-1$. Then $2h\le L$, $B,C'\le L-6$. Use the same two weighted reflection tests with $0\le i<L-1$. The degree at infinity is at most $A-1+2+i\le p-2$. Introduce the other cusp columns at cost $j+6$ for order $j$, and the pair columns at cost $\max(4,2s+2)$ for index $s$. At each cost allow only tests with $i$ strictly below that cost minus one. This includes the costs four and five for convenience. Every actual case has $L\ge6$.

Full rank in the first case or full prefix ranks in the second give the same contradiction to a nonzero digit as in the smaller range.

## All reductions at one cusp

By permutation symmetry a single noncuspidal reduction is impossible, since there is no point on the reduction line fixed by every permutation. Work at $(0,1,-1)$ in the chart $(x,y,-1)$ and write $w=y-1$. Use $\nu=P v_p$, so $\nu(p)=P$. Every $x,w$ has valuation at least one. As before the differential for the quotient and index $a$ is
$$
                         x^{a-1}y^{b-p}\,dx,
         \qquad a,b\ge1,\quad a+b<p,\quad u=a/(a+b)\pmod p.
$$
In what follows $b$ always denotes this index. Integrals in analytic disk parameters give abelian logarithm differences by the [disk integration argument](README.md#local-classes-with-prescribed-leading-logarithms).

### Both coordinates strictly inside the disk

First suppose $\nu(x),\nu(w)>1$ at every point. Use a comparison line $y=1+\lambda x$ with $\lambda\in p\mathbb Z_p$. Its residual polynomial is
$$
           (1+\lambda^p)x^P+\sum_{j=1}^{p-1}\binom pj\lambda^j x^{j-1}.
$$
Consequently the product of the $P$ coordinates is $p\lambda/(1+\lambda^p)$. For $D$ that product belongs to $p^2\mathbb Z_p$. Choose $\lambda$ to match it by Hensel's lemma after division by $p$. All points of the comparison divisor have $\nu(x)>1$ by the polynomial, and $\nu(w)>1$ as well.

In the cluster polynomials $Q,Q^0$ with parameter $x$ the top coefficients now agree and have $p$-adic valuation at least two. If the polynomials differ take $n$ as in (108), and let $m\le P-1$ be the largest index of difference of valuation $n$. In a telescoped monomial in $\Delta S_l$ the differing factor has index at most $P-1$. Every other factor of valuation $v$ in $p$-adic units has index at most $(P-1)v$, even at the top index. Hence
$$
               v_p(\Delta S_l)\ge n-1+\lceil l/(P-1)\rceil .
$$
The [cusp integral (2)](README.md#at-a-cusp) with $l=a+pj$ loses $j+v_p(j!)$ digits. For $j\ge P$ use the tail estimate at size $P-1$. For $1\le j<P$, surviving at level $n$ requires exactly $j+1$ factors since $l>j(P-1)$, with the following qualification. A factor of index $P$ counts as at least two units of valuation, and the differing factor of valuation $n+v$ counts as $1+v$. At total adjusted cost at most $j+1$, any index $P$ incurs deficit $P-2$ from the maximum weight $(j+1)(P-1)$. Since $l=a+(P+1)j$, this is impossible for $a,j\ge1$. An extra unit of valuation on any smaller index would lose at least $P-1$, also impossible. Thus the differing index is at most $m$ and
$$
                        a+pj\le m+(P-1)j,\qquad a+j<m .
$$
In $W_0$ each correction has degree at most $a+j$ in $U=1/u$, by the factor $b^j$ with $b=a(U-1)$. The ordinary index $m$ has nonzero leading term of degree $m$. All terms vanish at zero. There are $P-1$ other roots $U\in\mathbb F_p\setminus\{0,1\}$, impossible for $m\le P-1$. This proves equality with the comparison divisor.

### The totally ramified orbit

Otherwise one valuation is one, so there is just one local orbit with ramification index $P$ and residue field $\mathbb F_p$. In fact $\nu(w)=1$, since $\nu(x)=1$ and $\nu(w)>1$ would contradict $x^p+(1+w)^p=1$. Put $\mu=x/w$ and let $m$ be its residue in $\mathbb F_p$. Then
$$
 (1+\mu^p)w^P/p +\sum_{j=1}^{p-1}\binom pj w^{j-1}/p=0,                \tag{111}
$$
so $m\ne-1$. Choose a uniformizer $\rho$ with $\rho^P/p\in\mathbb Z_p^\times$ and $w/\rho\equiv1\bmod\rho$. Indeed lift the residue of $w^P/p$ to a rational unit and correct $w$ by a principal unit using Hensel's lemma. In the local field each integer has a unique expression
$$
                         \sum_{i=0}^{P-1} c_i\rho^i,\qquad c_i\in\mathbb Z_p.
$$
This follows from the distinct valuations modulo $P$ and the degree. Trace extracts $P c_0$ by the conjugates of $\rho$. In particular for valuation at least $l$ the trace has valuation at least $P\lceil l/P\rceil$ in the $\nu$ convention. At an exact multiple of $P$ the leading term survives trace.

In (111) put $w=\rho W$. At the given residues of $\mu,W$ the derivative with respect to $W$ is a unit. Thus $W$ is an integral power series about any lift $\mu_0\in\mathbb Z_p$ of $m$ on the open disk of this residue, with $W(\mu_0)\equiv1\bmod\rho$. In degrees one through $p-1$ in $\mu-\mu_0$ its coefficients are divisible by $p$, by formal implicit solution modulo $p$ since $\mu^p$ has no terms in those degrees. For each such rational local slope $\mu_0$, the point with $w=\rho W(\mu_0)$ and its conjugates form the whole residual divisor of $x=\mu_0(y-1)$ since $w$ has degree $P$.

### Unit slope

For regular primes from 17 the [one-cusp argument](cusp-jets.md) excludes the entire range $3d\le p+4$ below without using (110).

Suppose $m\ne0$. Take $\mu_0=c_0$ in the expansion of $\mu$. If $\mu\ne\mu_0$, set $\delta=\mu-\mu_0$ with
$$
                  \nu(\delta)=l=nP+k,\quad 1\le k<P,\quad d=P-k .
$$
Let $I_{ab}$ be the integral from $\mu_0$ to $\mu$. The logarithm entry for the difference from the comparison line is $\operatorname{Tr} I_{ab}$. We claim that these traces belong to $p^{n+1}\mathbb Z_p$ and that the digit after division by $p^{n+1}$ vanishes for $a>d$. For $a\le d$ the digit is a polynomial $z_a(b)$ of degree at most $d-a$, with
$$
               [b^{d-a}]z_a(b)=c\,m^{a-1}/(d-a)!                         \tag{112}
$$
for the same $c\ne0$ for every $a$.

To see this expand $(1+w)^{b-p}$ in powers $w^j$. At each $j$, after removing the binomial factor, the differential in $T=\mu-\mu_0$ has the form
$$
 \rho^{a+j} W^j(\mu W)^{a-1}(W+\mu W')\,dT .
$$
The remaining integral series inside this factor reduces modulo $\rho$ through degree $p-1$ to $(m+T)^{a-1}$. In particular the coefficient at $p-1$ vanishes modulo $\rho$, since $a\le p-2$. The term after integration of degree $i>1$ in $\delta$ has valuation strictly greater than $l$ after removing $\rho^{a+j}$. Indeed $il-Pv_p(i)>l$ except possibly at $i=p,l=1$, handled by the vanishing just established. For $v_p(i)\ge2$ use $p^{v_p(i)}-1>Pv_p(i)$. Thus the integral has valuation at least $l+a+j$ and the leading term at this precision is $\rho^{a+j}m^{a-1}\delta$ with any lift of $m$. The tail converges uniformly in the indicated expansion.

Taking traces gives the asserted divisibility and leaves only $j\le d-a$ in the digit. At $j=d-a$ the valuation is exactly $(n+1)P$, so the trace of $\rho^d\delta$ divided by $p^{n+1}$ gives a nonzero common factor. The leading coefficient of $\binom{b-p}j$ now proves (112).

Apply the three quotient equations to this trace digit. With $U=1/u$, multiply the row at $t$ by $U^{-t}$. It becomes the following polynomial vanishing on $\mathbb F_p\setminus\{0,1\}$.
$$
                 \sum_{a=1}^{d} a^t\binom{aU}a z_a(a(U-1)),
                         \qquad t=-1,0,1 .                                \tag{113}
$$
Absent indices vanish by the binomial just as in (22). The expression has degree at most $d\le P-1$ and vanishes at zero as well, hence is identically zero. By (112) its coefficient of degree $d$, multiplied by $m d!/c$, is
$$
              \sum_{a=1}^d \binom da a^{d+t}m^a
                 =\left.(M\partial_M)^{t+1}V_d(M)\right|_{M=m}.
$$
Since $m$ is a unit, simultaneous vanishing would give a triple root in (110). This contradiction forces equality with the comparison line.

### Zero slope

Let $m=0$. At $\mu=0$ the solution of (111) gives $1+\rho W(0)=\zeta$, a primitive $p$th root of unity with $\zeta-1\equiv\rho\bmod\rho^2$. Choose $\mu_0\in p\mathbb Z_p$ so that $x_0=\mu_0\rho W(\mu_0)$ has the same coefficient of $\rho^1$ as the given $x$. Indeed that coefficient of $x$ belongs to $p\mathbb Z_p$ since $\nu(x)\ge2$. The corresponding coefficient of $\mu_0\rho W(\mu_0)$ is an integral series in $\mu_0$ with zero constant term and unit linear coefficient, so the choice exists by Hensel's lemma.

Both points have $y$ coordinate differing from $\zeta$ by valuation greater than one in the $\nu$ convention, and both $x$ coordinates have valuation at least two. Thus the graph is $y=\zeta(1-x^p)^{1/p}$ using the branch at zero. If $x\ne x_0$, put $l=\nu(x-x_0)\ge2$, $n=\lceil l/P\rceil$, $r=nP-l$. Then $0\le r\le P-2$ since $l\not\equiv1\bmod P$.

In the integral the terms at index $j$ are
$$
 \zeta^b(-1)^j\binom{b/p-1}j
                        \frac{x^{a+pj}-x_0^{a+pj}}{a+pj} .
$$
At $j\ge1$ the valuation is at least $l+2(a+pj-1)-P(j+v_p(j!))>l+P$, using $P v_p(j!)\le j-1$. At $j=0$ the difference of powers has valuation at least $l+2(a-1)$. Expand $\zeta^b$ in powers of $\zeta-1$. The trace again belongs to $p^n\mathbb Z_p$, and its digit $z_a(b)$ after division by $p^n$ is zero if $2(a-1)>r$. Otherwise it has degree at most $r-2(a-1)$ in $b$. For $a=1$ the top coefficient is nonzero, since $(\zeta-1)^r(x-x_0)$ has exact valuation $nP$ and $r!$ is a unit.

Now use (113) at $t=0$ with the sum through $P-1$, allowing the zero columns. The contribution at $a=1$ has degree $r+1$ with nonzero top coefficient, and every other contribution has smaller degree. Since $r+1\le P-1$ the same root count gives a contradiction. This finishes the single-cusp case and the proof of the criterion.

## Numerical and formal checks

The computation of (110) uses $R=\gcd(V_d,V_d')$ and checks the allowed roots of $\gcd(R,R')$. All degrees are below $p$. The degree bound ensures that each differentiation reduces a positive root multiplicity by exactly one. Among the [420,069 polynomials](pencil_slope.txt) at the 363 primes from 11 through 2477 there are 351 with a repeated root. None has a triple root at an allowed slope. The [program](pencil_slope.py) updates powers of $a$ while increasing $d$ and uses the factorial ratio for consecutive binomial coefficients. Its output records the prime, number of polynomials and number having some repeated root over the algebraic closure.

The [binomial test](direct.cpp) uses the [same exact arithmetic and rank procedure](direct.md#exact-arithmetic-and-replays) with the dimensions above. The [reference test](direct.py) checks 142,665 entries at the fourteen nonsplit primes from 11 through 113 against a sum over the original triples. The integer and accelerated builds agree on those entries and the rank records at 293, 503 and 1013. [The records](pencil.txt) have the same format as in the smaller range. All three ordinary tests and the 1,101,552 prefixes at the two signs and costs four through $g-1$ pass over all 396 nonsplit primes below 6000. The [higher range](rigidity.md#using-the-degree-p--1-tests) also gives information through degree $p-2$ independently of the slope calculation.

Run with assertions enabled, python-flint, and on macOS for the accelerated variant.

```sh
c++ -O3 -std=c++17 -DPENCIL direct.cpp -framework Accelerate -o /tmp/fermat-pencil
c++ -O3 -std=c++17 -DPENCIL -DINTEGER_PRODUCTS direct.cpp -o /tmp/fermat-pencil-int
export VECLIB_MAXIMUM_THREADS=1
python direct.py --pencil compare /tmp/fermat-pencil /tmp/fermat-pencil-int
python direct.py --pencil /tmp/fermat-pencil 11 6000 > /tmp/fermat-pencil.txt
python direct.py --pencil audit /tmp/fermat-pencil.txt 6000
cmp /tmp/fermat-pencil.txt pencil.txt
python pencil_slope.py 11 2500 > /tmp/fermat-slope.txt
cmp /tmp/fermat-slope.txt pencil_slope.txt
```

[Pencil.lean](Pencil.lean) checks the pole and cost budgets, the integer alternatives, the correction and valuation inequalities, and the Euler derivative and polynomial vanishing implications. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Pencil.lean` from `notes/uniform-fermat/lean`. The finite calculations, the analytic trace argument and the geometric and arithmetic inputs are outside Lean.

## Direct evaluation at the slopes

As an independent way to check (110), [the field calculation](slope.cpp) evaluates $V_d(M)$ at every allowed $M$. Store its coefficients at $2j$ and $2j+1$ in two rows. Multiply these rows by the matrix $((m^2)^j)$ for $1\le m\le g$. For $M=m,-m$ the value is the product in the even row plus $M$ times the product in the odd row. This covers $\mathbb F_p^\times$, skipping only $M=-1$ at the root test. On each zero the program evaluates the polynomial again together with its first and second derivatives by Horner's rule, and checks that at least one derivative is nonzero. The matrix products use the [exact binary64 bounds](direct.md#exact-arithmetic-and-replays), with inner dimension at most $g$ and entries in $[0,p-1]$. The remaining arithmetic uses integer remainders.

The [comparison](slope.py) computes coefficients by integer binomial coefficients and evaluates by modular powers on all 116,418 polynomial and slope pairs at the 26 primes from 11 to 113. The complete lists of 1,414 roots with both derivative values agree. The [records](slope.txt) give $p$, number of polynomials, number of roots and number of double roots at allowed slopes. This last count can exceed the number of polynomials with repeated roots. For example at $p=193$ the polynomial of index 53 has two double roots, 121 and 127, with second derivatives 123 and 36. The audit checks the prime list and ranges. To reproduce the actual tests, regenerate the table with the executable.

```sh
c++ -O3 -std=c++17 slope.cpp -framework Accelerate -o /tmp/fermat-slope-fast
export VECLIB_MAXIMUM_THREADS=1
python slope.py compare /tmp/fermat-slope-fast
python slope.py /tmp/fermat-slope-fast 10000 > /tmp/slope-fast.txt
python slope.py audit /tmp/slope-fast.txt 10000
cmp /tmp/slope-fast.txt slope.txt
```

At all 1,225 primes from 11 to 9973, among 5,733,929 polynomials there are 5,731,277 roots at allowed slopes counting each distinct root once per polynomial, including 1,215 double roots and no triple root. This completes the degree-$p-1$ criterion also at the 227 split primes between 6000 and 10000 and the 122 nonsplit primes between 7700 and 10000 using the [higher matrix records](pencil_high.txt). This gives 1,128 exponents in all.
