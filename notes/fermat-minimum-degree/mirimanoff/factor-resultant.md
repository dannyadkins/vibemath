# What a factorization of the Mirimanoff polynomial would force

Let $p\ge11$ be prime, $n=p-1$, and $b=1,2$ according as $p=5,1\bmod 6$. Put $Q=X^2-X+1$, $B=X^2(X-1)^2$, $J=Q^3/B$, and write
$$
 P=(X^p+(1-X)^p-1)/p=X(X-1)Q^b R,\qquad R=B^N T(J).
$$
Here $T=T_p$ is the monic invariant of degree $N=(p-3-2b)/6$. Its roots are real and negative. A monic factor $G$ of degree $k$ corresponds to $g=B^kG(J)$ of degree $d=6k$. Every rational irreducible factor arises this way. These facts about the invariant are due to Helou. [Tzermias, §2](https://doi.org/10.4153/CMB-2007-030-7) · [Nanninga, introduction](https://doi.org/10.1017/S1446788712000195)

**Unconditional theorem, proof draft.** For every nontrivial monic factorization $T=GH$ over $\mathbb Z$, put $k=\min(\deg G,\deg H)$. If $p\ge512$, then
$$
                 \log|\operatorname{Res}(G,H)|\ge pk/24.                  \tag{1}
$$
For all sufficiently large $p$, a prime $q\nmid p-1$ divides this resultant and satisfies $q\gg\max\{\sqrt{k\log(2k)},(\sqrt p\,k\log p)^{1/3}\}$. In particular $q\gg p^{5/18}(\log p)^{1/9}$, using the effective lower bound on $k$ in the [integral-point theorem](fermat-line.pdf). At such a prime the two factors have a common root over the algebraic closure of the residue field. The constants are absolute.

Thus the integral invariant algebra $\mathbb Z[J]/T$ has no nontrivial idempotent for every prime $p\ge11$. Indeed any idempotent gives a partition of the rational factors into two groups with unit resultant: its polynomial representative is zero modulo one group and one modulo the other, by monic division. For $p<512$ one can use Tzermias's irreducibility check through 997. For sufficiently large $p$ the same connectedness holds after inverting $p-1$ and all primes up to $c p^{5/18}(\log p)^{1/9}$ for a sufficiently small absolute $c>0$. Irreducibility over $\mathbb Q$ remains open here.

## The derivative on each six-element orbit

For a negative invariant root $j$, let $u>1$ be the unique solution of $(u-1)^3/u^2=|j|$. Set $z=1/2+i\sqrt{u-1/4}=r e^{i\theta}$. Then $r=\sqrt u>1$, $J(z)=j$, $1-z=\bar z$ and $\pi/3<\theta<\pi/2$. Its six transforms under $x\mapsto1-x,1/x$ have moduli $r,r,1,1,1/r,1/r$; the two largest moduli occur at $z,\bar z$. The projective height budget on a union of these orbits is exactly its logarithmic Mahler measure $m(g)=2\sum_j\log r_j$, since the maximum of $1,|x|,|1-x|$ is $r$ on the first two transforms and one on the other four. The finite places cost zero.

The identity $2r^p\cos(p\theta)=1$ controls the derivative uniformly even for roots near $Q=0$. Write $\delta=\theta-\pi/3$. In fact $p\delta>2\pi/3$. For $p=5\bmod6$, the cosine stays at least $1/2$ up to that point, whereas $(2\cos\theta)^p/2<1/2$. For $p=1\bmod6$, until the first zero of $\cos(p\theta)$ the logarithm of $2\cos(p\theta)/(2\cos\theta)^p$ decreases strictly from zero, by differentiating. The cosine then stays nonpositive through $p\delta=2\pi/3$.

Each half-open interval $j\pi\le p\delta<(j+1)\pi$ contains at most two of these upper-half-plane roots. It meets at most one open positive-cosine component. On that component the logarithmic derivative vanishes only if $(p-1)\theta\in\pi\mathbb Z$, at most once on an interval of length $\pi/p$. Also $\log r=-\log(2\cos\theta)\ge\sqrt3\,\delta$. Since $\pi\sqrt3(p-1)/p>9/2$, the numbers $s_j=r_j^{-(p-1)}$ in the first interval are below $e^{-3}$, and those in interval $l\ge1$ are below $e^{-9l/2}$. In particular
$$
 6\sum_j -\log(1-s_j)
 \le \frac{12}{1-e^{-3}}\left(e^{-3}+\frac1{e^{9/2}-1}\right)<1 .
$$

At a vertical root, $P'(z)=(z^{p-1}-1)/(1-z)$, so its modulus is $r^{p-2}|1-z^{-(p-1)}|$. Differentiating the rational identities $P(1-X)=P(X)$, $P(1/X)=-P(X)/X^p$ at a root gives a derivative product over the six transforms of $r^{2(p-2)}|1-z^{-(p-1)}|^6$. Over all roots of $g$ the absolute product of $X(X-1)$ is one and that of $Q$ is $G(0)^2$, by $Q^3=JB$ and the unit constant terms of the fibers. Therefore for **every** monic rational factor, including the whole polynomial,
$$
 \left|\log\big|\operatorname{disc}(g)\operatorname{Res}(g,R/g)\big|
                -(p-2)m(g)+2b\log G(0)\right|<1 .                       \tag{2}
$$
The constant is independent of the exponent, degree and choice of factors.

## From the derivative to the resultant

Put $h=m(g)/d$. If $r_0$ is the geometric mean of the $k$ radii, Jensen's inequality applied to the concave function $2t+3\log(1-e^{-2t})$ gives
$$
  1\le G(0)^{1/k}\le (r_0^2-1)^3/r_0^4.
$$
Hence $h=\frac13\log r_0>\log(6/5)$, by substitution at $r_0=(6/5)^3$ and strict monotonicity. Put $A=m(X+Y-1)$. Jensen's formula writes $A$ as the integral of $\log(2\cos(\theta/2))/\pi$ over $0\le\theta\le2\pi/3$. The trapezoidal lower sum with vertices $0,\pi/3,2\pi/3$ gives $A\ge\log(6)/6$ by concavity.

The [monomial determinant argument](dominant-factor.md#an-upper-bound-that-detects-an-unbalanced-factorization) gives
$$
  \log|\operatorname{disc}(g)|\le 2(d-1)m(g)-d(d-1)A+d\log(d(d+1)/2).
$$
It applies to a squarefree product as well: evaluation of polynomials of degree less than $d$ at its $d$ distinct roots is still Vandermonde, and the integral relations are still exactly the multiples of the line equation in that degree range. The projective height sum equals $m(g)$ as above. Two sextic fibers $Q^3-jB,Q^3-j'B$ have resultant $(j-j')^6$, since $B$ has norm one in each fiber. Thus $|\operatorname{Res}(g,R/g)|=|\operatorname{Res}(G,H)|^6$. Combining this with (2) for the smaller factor gives
$$
 6\log|\operatorname{Res}(G,H)|>
 d\left((p-2d)\log(6/5)+(d-1)\log(6)/6-\log(d(d+1)/2)\right)
 -2b\log T(0)-1 .                                                        \tag{3}
$$
Here $T(0)=1$ or $(p-1)/6$, respectively. For $p\ge512$ use $\log(6/5)>1/6$, $d\le p/2$, $d\ge6$, and
$$
 p/24 > 1/3+(8/3)\log p .
$$
The last inequality holds at 512 and the difference increases thereafter. Substitution yields (1). The [Lean inequalities](ResultantBudget.lean) include the combination of the two positive archimedean terms.

For the nonzero étale algebra $\mathbb Q[J]/T$, put $I_p=[\mathcal O:\mathbb Z[J]/T]$, with $\mathcal O$ the product of the rings of integers of its field factors. Every cut resultant divides $I_p$, since the inclusion in $\mathbb Z[J]/G\times\mathbb Z[J]/H$ has index $|\operatorname{Res}(G,H)|$ by the Sylvester determinant. Consequently any reducible sequence satisfies $\log I_p\gg p^{4/3}/(\log p)^{2/3}$. A uniform smaller upper bound would suffice for eventual Mirimanoff irreducibility without an $abc$ assumption.

## How much of a resultant can come from small primes?

Let $W_n^*$ be the absolute product of the nonzero numbers $1+\zeta-\eta$ for $\zeta,\eta\in\mu_n$. It is a positive integer. The [local Wendt calculation](wendt-valuations.md) proves, uniformly in $q,n$,
$$
 v_q(W_n^*)\log q\ll n(\log q+q),\qquad
 \sum_{q\mid n} v_q(W_n^*)\log q\ll n\log(2n).
$$
We have $|\operatorname{disc}R|\mid W_n^*$, including when $6\mid n$. To check this, $P'=X^n-(1-X)^n$ has leading coefficient $n$ and roots $\zeta/(1+\zeta)$ for $\zeta\in\mu_n\setminus\{-1\}$. The resultant of $R,P'$ is divisible by $\operatorname{disc}R$, as $P=X(X-1)Q^bR$. Homogenize $R$ as $L(t)=(1+t)^{\deg R}R(t/(1+t))$. Since $\prod_{\zeta\ne-1}(1+\zeta)=n$, the absolute resultant is $|\prod_{\zeta\ne-1}L(\zeta)|$. For $\zeta\ne-1$ with $1+\zeta+\zeta^2\ne0$,
$$
 p\zeta(1+\zeta+\zeta^2)^b L(\zeta)=(1+\zeta)^n-1 .
$$
At $-1$ the Wendt product is a unit. The only other exceptional $\zeta$ are the two primitive cube roots when $6\mid n$. There $1+\zeta$ is a sixth root of unity. At the corresponding root of $Q$, $P''=n$, so $R=n/6$ by the double-root formula. The regularized Wendt product at each such $\zeta$ is $n(1+\zeta)^{n-1}$, a multiple of $L(\zeta)$ in the cyclotomic integers. Multiplying yields the stated integer divisibility. [Helou's discriminant formula in the case $6\nmid n$](https://doi.org/10.1090/S0025-5718-97-00870-3)

Write $C=|\operatorname{Res}(G,H)|$. Then $C^{12}\mid|\operatorname{disc}R|$. By the local bound and the Chebyshev bound for the number of primes, the part of $\log C$ at primes $q\le Y$ or $q\mid n$ is $O(pY^2/\log(2Y)+p\log p)$ for $Y\ge2$. The effective integral-point theorem gives $k\gg (p/\log^2(2p))^{1/3}$, uniformly over all cuts. Taking $Y=c\sqrt{k\log(2k)}$ for sufficiently small absolute $c>0$, the displayed error is less than half the lower bound in (1) for large $p$. The second local bound in the [short-relation argument](wendt-valuations.md#a-shorter-relation-at-a-prime-away-from-the-order) gives the alternative upper bound $O(pY+\sqrt p\,Y^3/\log(2Y)+p\log p)$ for the same part. Take $Y=c(\sqrt p\,k\log p)^{1/3}$. The effective lower bound on $k$ gives $Y=o(k)$ and $\log Y\gg\log p$ uniformly. Again a sufficiently small absolute $c$ leaves at least half the resultant above $Y$ and away from the divisors of $n$. Using the stronger of the two thresholds proves the prime-divisor and connectedness claims.

There is an unconditional consequence for the discriminant even when $T$ is irreducible. The fiber discriminant is $j^4(4j-27)^3$ by direct calculation, and $4^N T(27/4)=R(2)=(2^{p-1}-1)/(p3^b)$. The fiber resultant formula gives
$$
 \log|\operatorname{disc} R|=6\log|\operatorname{disc}T|+
        4\log T(0)+3\log(4^N T(27/4)).
$$
In particular $\log|\operatorname{disc}T|\gg p^2$ by (2) and the height lower bound. At $q=p$, the unramified residue pairs in the local proof are all in $\mathbb F_p$, and the number with valuation exceeding one is $O(p^{2/3})$: their first coordinates annihilate $((1+X)^p-1-X^p)/p\bmod p$, which is the finite logarithm up to sign and changing $X$ to $-X$. The norm bound in that proof gives $v_p(W_n^*)\log p=O(p^{5/3}+p\log p)$. Consequently at least a fixed positive fraction of $\log|\operatorname{disc}T|$ is contributed by primes $q\nmid p(p-1)$ with $q>c\sqrt{p\log p}$ for an absolute $c>0$. This statement concerns the polynomial discriminant, including index factors. [Heath-Brown, Lemma 4](https://ora.ox.ac.uk/objects/uuid%3A455db511-6d3c-433c-b391-7b7dc22b723c)

## A finite test without rational factorization

The [integer certificate](resultant_index.py) bounds $C$ prime by prime before applying (3). If $q^v\Vert|\operatorname{disc}T|$, its contribution is at most $q^{\lfloor v/2\rfloor}$. For a proven prime, factor $T=\prod\phi_i^{e_i}\bmod q$ and lift each monic $\phi_i$ to $\mathbb Z[J]$. If a residue factor divides both $G,H\bmod q$, then $e_i\ge2$ and $\phi_i$ divides $(T-\prod\widetilde\phi_j^{e_j})/q\bmod q$. Indeed evaluate at a root of $\widetilde\phi_i$ in the unramified extension: both factors are multiples of $q$ there. If all such $\phi_i$ have degree greater than $k$, this prime contributes zero. An untreated integer part $U$ of the discriminant contributes at most $\lfloor\sqrt U\rfloor$. Cyclotomic trinomial norms are used to find divisors efficiently; no completeness of this list or prime status of any untreated cofactor is needed. Compare the upper bound raised to the sixth power to the exponential of (3) using integer powers and $e<3$.

Of the 25 sample exponents from 67 to 499, the implemented bound alone excludes every cut at 22. At 157 and 241 it leaves invariant degrees 1 through 3, and at 499 only degree 1, all ruled out by the [separate all-exponent small-factor theorem](small-factors.md). These cases already have known irreducibility certificates. They test the criterion, including its treatment of unfactored integers. The estimate for all primes in (1) and the connectedness assertion do not use this sample.
