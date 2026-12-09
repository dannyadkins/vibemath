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

## A finite height budget and a wider choice of slopes

Take $n=p-1$ and list all $n$ roots $a_i$ of the section with their multiplicities. Write $M_i=\max(1,|a_i|,|1-a_i|)$ and use the same $H_n$ as in (2). Then
$$
 n\sum_i\log M_i\ \le\ (n+1)H_n+(2n+1)\log(2n+3)+n\log6,\qquad
 2H_n\le n\log2.
 \tag{4}
$$
Both inequalities are finite and unconditional. The first applies directly to the complex roots of the Fermat polynomial. [Lean proof](LineSampling.lean)

For the first inequality choose $t$ among $2,4,\ldots,2n+2$ at distance at least one from all $|a_i|^n$. Each of the $n$ roots rules out at most one choice. Write $r=t^{1/n}$ and $s=-r$. For each $i$,
$$
 \max(1,|a_i|)^n\le(t+1)|a_i^n-s^n|
       =(t+1)\prod_{\xi^n=1}|a_i-s\xi|.
$$
Indeed the modulus on the right before multiplication by $t+1$ is at least one by the reverse triangle inequality, and $|a_i|^n\le |a_i^n-s^n|+t$. At $s\xi$ one has $|1-s\xi|\le r\max(1,|1+\xi|)$. The section identity bounds the product over $i$ by $3r^{n+1}\max(1,|1+\xi|)^{n+1}$. Multiply, interchange the two finite products, take logs, and use $r^n=t$. Including the complementary coordinate costs at most $n\log 2$ in (4) because $|1-a_i|^p\le 1+|a_i|^p$. For the second inequality, pair each $\xi$ with $-\xi$. The two lengths $|1+\xi|,|1-\xi|$ have squares summing to four. If both lengths exceed one, their product is at most two. Otherwise the larger one is at most two. This gives at most $\log 2$ per pair.

One can now normalize $u=L_f/H_n$, $t=\deg f/n$, and $D=D_p/(nH_n)$ in the split argument. The determinant loss coefficient $n\log2/(4H_n)$ is at least $1/2$. Since $H_n\ge n/6$, (4) yields $(L_f+L_g)/H_n\le 1+O(\log n/n)$. The normalization uses the same discrete height on both sides throughout.

For example, the radical slope $41/40$ in (2) gives $\liminf D\ge39/41$. The slope $s=9/4$ in the unit-point bound permits a degree proportion $t\ge1/5$ for the smaller full block at large $n$. With the accumulated upper-bound errors at most $1/20000$ each, the remaining comparison is
$$
 \begin{split}
 s t^2/2 &\le (2st-1)u+1/20000,\\
 D &\le 2(1-t)-2(1-2t)u-\big((1-t)^2+t^2\big)/2+1/20000 .
 \end{split}
$$
Lean proves that these are incompatible with $1/5\le t\le1/2$, $0\le u\le2$ and $D\ge19/20$. Thus the analytic part can be checked without evaluating a circle integral or extracting a convergent subsequence. To finish the line theorem in Lean, the comparisons must still be derived for the same proposed split, including the sum of the unit-height inequalities over its actual irreducible factors and the uniform error terms. [Finite contradiction](LineDeterminant.lean)

### A route through individual fields

The [maximal-order lower bound](../conic-exclusion/contact-discriminant.md) permits a shorter proof strategy. Here $D$ denotes the log product of the *field* discriminants divided by $nH_n$. Work at radical slope $81/80$, so the limiting lower coefficient is $79/81>97/100$. Work at discriminant slope $9/4$ on the units. Every residual orbit eventually has degree at least $11n/50$, since $11/50<2/9$. Each orbit field has discriminant dividing the discriminant of its monic minimal polynomial. Apply (1) to those individual polynomials, put $t=d_{\max}/n$, and keep just the negative quadratic term from the largest orbit. Inequality (4) then gives
$$
 D\le 2t-t^2/2+o(1).
$$
Indeed $\sum_i d_i L_i\le d_{\max}\sum_i L_i$, the factorial errors sum to $O(n\log n)$ since $\sum_i d_i\le n$, and the standard fields cost $O(1)$. Three or more residual orbits would force $t\le14/25$. On that interval the upper coefficient is at most $602/625$, strictly below $97/100$. Lean checks this contradiction with additive upper error $1/20000$. Thus after deriving the estimates for individual orbit fields, only a pair of residual orbits would require the two-block argument. In the pair case the smaller block is itself one field, the two degrees add to $n-O(1)$, and the scalar contradiction above applies with these bounded discrepancies absorbed in the errors. Each index comparison takes place inside one number field. Resultants between different orbits drop out of the argument. The per-field comparison between conjugate sums, heights and discriminants and the uniform error estimates still need integration in Lean. [Field lower bound](LineFieldDiscriminant.lean) · [Scalar contradiction](LineDeterminant.lean)

## Verification and scope

Lean proves the lower bound for the actual two integer polynomial discriminants from the supplied proposition, including the local-to-global sum. Lean also proves the finite upper bound for a complex polynomial with a given root list and the final scalar contradiction. The finite sampling proof supplies the global archimedean height budget, and its scalar contradiction allows explicit slack. The aggregation of unit heights and determinant estimates into the two inequalities for the same integer blocks remains manuscript mathematics. An end-to-end Lean theorem asserting eventual irreducibility of $R_p$ remains open. The method leaves a finite exceptional range and points off the line to the larger minimum-degree problem.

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

For the finite sampling argument, follow the [point-field build instructions](../conic-exclusion/contact-discriminant.md#reproduction), compiling `LargePointField.lean` with `-R "$src" -o .lake/build/lib/lean/LargePointField.olean`, then run `lake env lean "$src/LineSampling.lean"`.
