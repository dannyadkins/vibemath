# A determinant proof of the eventual Mirimanoff implication

Let $R_p$ be the monic residual factor of $(X^p+(1-X)^p-1)/p$ after removing the cusps and the primitive sixth roots. For prime $p\ge 11$ its degree is $p-5$ if $p\equiv5\bmod 6$ and $p-7$ if $p\equiv1\bmod 6$. Mirimanoff asked whether $R_p$ is irreducible over $\mathbb Q$. This note gives a conditional proof draft for sufficiently large $p$ using two fixed evaluations of the supplied all-fields $abc$ bounds. The comparison concerns points on $X+Y=Z$. [Mirimanoff's question and earlier degree bounds](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/on-cauchyliouvillemirimanoff-polynomials/C6022F5429C8B766461520FE9A42F0C8)

## The determinant

For any $d$ complex nodes $x_i$ put $M_i=\max(1,|x_i|,|1-x_i|)$ and $k=\lfloor(d+1)/2\rfloor$. Form the square matrix whose column $j$ evaluates $(1-X)^{2j}$ for $0\le j<k$ and $X^j$ for $k\le j<d$. Write $V$ for the ordinary Vandermonde matrix. The new determinant is exactly
$$
             (-2)^{k(k-1)/2}\det V .
$$
Indeed $(1-X)^2=1+X(X-2)$. Unit triangular column operations change the first $k$ polynomials to $X^j(X-2)^j$. In the coefficient matrix their first nonzero entries are $(-2)^j$ at index $j$, while all degrees are at most $d-1$. Every term of the original determinant has absolute value at most $\prod_i M_i^{d-1}$. Squaring and taking logarithms gives, for any monic separable polynomial $f$ with these roots,
$$
 \log|\operatorname{disc} f|
 \le 2(d-1)\sum_i\log M_i-k(k-1)\log 2+2\log(d!).
 \tag{1}
$$
The negative quadratic term detects a split. The Lean proof identifies the squared Vandermonde with the complex polynomial discriminant via the resultant of the polynomial and its derivative. [Lean determinant and discriminant bounds](LineDeterminant.lean)

## The arithmetic lower bound

Put $n=p-1$ and $K=\mathbb Q(\mu_n)$. For every $\zeta^n=1$, put $y=(1+\zeta)^n-1$. Count pairs $(\zeta,\mathfrak q)$ for which $v_{\mathfrak q}(y)=1$ and $\mathfrak q\nmid 6n(n+1)$, giving each pair weight $\log N\mathfrak q/[K:\mathbb Q]$. Omit zero differences. Call the sum $W_n$ and put $H_n=\sum_{\xi^n=1}\log^+|1+\xi|$ over the complex roots, with $\log^+0=0$.

For an all-fields height bound at radical slope $a>0$ and discriminant coefficient $B\ge0$, Lean proves
$$
 (2-a)nH_n \le a W_n+
 n\{a[\log(6n(n+1))+3\log2]+2[B\log n+C(1+\log n)^E]\}.
 \tag{2}
$$
The proof counts prime ideals in the actual cyclotomic integer ring. Distinct valuations receive double weight, then the full valuation sum is subtracted to leave a lower bound for the primes occurring exactly once. The exceptional primes are charged separately. The finite sum of critical heights is exactly $H_n$. The second moment of the roots of unity also gives $n\le6H_n$ for $n>1$. Consequently each $c<(2-a)/a$ satisfies $c nH_n\le W_n$ for all sufficiently large $n$. Under the supplied slope-one statement this holds for *every* $c<1$. [Lean prime-ideal and height proofs](CriticalPrimeWeight.lean)

Let $A=(2\pi)^{-1}\int_0^{2\pi}\log^+|1+e^{i\theta}|\,d\theta$. The integrand is continuous even at $\pi$ with the displayed convention, so $H_n/n\to A$. Also $0<A\le(2/3)\log2$ since the integrand is positive on two thirds of the circle and bounded by $\log2$.

In a putative split $R_p=f_0g_0$, distribute the standard factors to produce integral monic blocks $f,g$ of the full section $F=X^p+(1-X)^p-1=pfg$. Put one copy of the quadratic in each block when its multiplicity is two. Each block is separable because the residual roots are simple. The standard roots contribute zero to the height sum, and the degrees of the two blocks differ from the corresponding residual degrees by at most six. Write $D_p=\log|\operatorname{disc} f\,\operatorname{disc}g|$.

The actual integral representative of the critical point associated with $\zeta$ is
$$
        x=\zeta(1+\zeta)^{n-1}(1-y),\qquad y=(1+\zeta)^n-1.
$$
Modulo any ideal containing $y^2$, one has $(1+\zeta)x=\zeta$, $F(x)=-y$ and $F'(x)=0$. Indeed $(1+\zeta)^n(1-y)=(1+y)(1-y)=1$ in the quotient. Thus the first-order value at a counted prime forces exactly one block to vanish there, and its derivative also vanishes. Distinct parameters give distinct residues of $x$. The divided difference of $T^n-1$ at coincident residues would be $n\zeta^{n-1}$, a unit modulo every retained prime, so the roots of unity remain distinct there.

If $r$ such centers belong to a block at $\mathfrak q$, its discriminant belongs to $\mathfrak q^r$. In the Sylvester determinant use the $r$ evaluation rows, then coefficient rows for the remaining degrees. The change-of-basis determinant is a Vandermonde in the $r$ selected nodes, nonzero modulo $\mathfrak q$. Taking ideal norms of the rational integer $|\operatorname{disc} f\,\operatorname{disc}g|$ gives $D_p\ge W_n$. This comparison for any factorization $F=pfg$ into positive-degree monic integral blocks of nonzero discriminant product holds without an $abc$ assumption. [Lean specialization for the Fermat polynomial](CriticalSpecialization.lean) · [Ideal-power discriminant proof](CriticalFactors.lean)

The Lean endpoint under the supplied hypothesis gives $D_p\ge c nH_n$ for every fixed $c<1$ and all sufficiently large $n=p-1$, uniformly over both blocks. A consequence free of circle sums is $D_p\ge b n^2$ for every fixed $0\le b<1/6$ and all sufficiently large $n$. The polynomial identity and proof also apply to composite exponents whenever such a factorization exists.

In particular, at the single supplied radical slope $a=129/128$ this gives
$$
                  \liminf D_p/(Ap^2)\ge127/129 .
                  \tag{3}
$$

## An incompatible upper bound for a split

Suppose infinitely many primes admit a split. Label the smaller full block $f$, put $d=\deg f$, and write $L_f=\sum_{f(x)=0}\log\max(1,|x|,|1-x|)$. The total $L_f+L_g$ is at most $pA+\log6$. Indeed $|1-x|^p\le 1+|x|^p$ at every root, and Jensen's formula on the unit circle applied to the Fermat section bounds the sum of $\log^+|x|$ by $pA+\log3$. The removed monic factors have zero logarithmic Mahler measure.

Each residual root and its complement are units. In the field of one root $x$ the supplied slope-two bound at $s=65/32$ yields $p h(x)\le s\log|\operatorname{Disc}\mathbb Q(x)|/[\mathbb Q(x):\mathbb Q]+O((1+\log p)^E)$. The polynomial discriminant of a block is divisible by the product of the field discriminants of its irreducible constituents, by the index and resultant formulas. Multiply the point bound by each residual degree and sum. Each block contains a positive-degree residual constituent by construction. Replacing $h(x)$ by the mean of $\log M_i$ costs at most $\log2/p$ per root. This gives
$$
              p L_f\le s\log|\operatorname{disc} f|+o(p^2).
$$
At this same slope the unit height gap bounds the degree of every residual irreducible constituent below by a positive multiple of $p$, uniformly for large $p$. [Lean unit degree theorem](LineUnitDegree.lean)

Pass to a subsequence on which $t=d/p$ and $u=L_f/(pA)$ have limits, denoted by the same letters. Thus $0<t\le1/2$ and $0\le u\le1$. Put $b=(\log2)/(4A)\ge3/8$. Applying (1) first to $f$, and then to both blocks, gives
$$
 \begin{aligned}
 sb t^2 &\le (2st-1)u,\\
 \limsup D_p/(p^2 A)&\le 2(1-t)-2(1-2t)u-b[(1-t)^2+t^2].
 \end{aligned}
$$
Here $k(k-1)=d^2/4+O(d)$ and $\log(d!)=O(d\log d)$. Both inequalities remain valid with $b=3/8$. In particular $2st-1>0$. Eliminating $u$ gives the upper bound $1-\tfrac12[3/8-(s-1)/(s+1)]=1525/1552$. For the elimination set $b_0=(s-1)/(s+1)$ and use
$$
 (2st-1)\{2t-1+b_0[(1-t)^2+t^2]\}+2(1-2t)sb_0t^2
   =\frac{2((s+1)t-1)^2}{s+1}.
$$
The lower bound (3) exceeds this upper bound by $379/200208$. This contradicts the sequence of splits. [Lean proof of the numerical contradiction for all admissible $t,u$](LineDeterminant.lean)

## Verification and scope

Lean proves the lower bound for the actual two integer polynomial discriminants from the supplied proposition, including the local-to-global sum. Lean also proves the finite upper bound for a complex polynomial with a given root list and the final scalar contradiction. The Jensen and circle-limit steps, the aggregation of unit heights into the archimedean upper bound for these same blocks, and the passage to subsequential limits are manuscript mathematics. An end-to-end Lean theorem asserting eventual irreducibility of $R_p$ remains open. The method leaves a finite exceptional range and points off the line to the larger minimum-degree problem.

From `notes/uniform-fermat/lean` in the repository run

```sh
src=../../fermat-minimum-degree/mirimanoff
lake build UniformFermat.Input Mathlib.NumberTheory.NumberField.Cyclotomic.Basic Mathlib.Tactic
lake build Mathlib.LinearAlgebra.Vandermonde Mathlib.LinearAlgebra.Matrix.AbsoluteValue
lake build Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.Analysis.Normed.Unbundled.RingSeminorm
lake env lean -R "$src" -o .lake/build/lib/lean/CriticalPrimeWeight.olean "$src/CriticalPrimeWeight.lean"
lake env lean -R "$src" -o .lake/build/lib/lean/CriticalFactors.olean "$src/CriticalFactors.lean"
lake env lean "$src/CriticalSpecialization.lean"
lake env lean "$src/LineDeterminant.lean"
```
