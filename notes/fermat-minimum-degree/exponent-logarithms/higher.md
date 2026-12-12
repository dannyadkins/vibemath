# More equations from the sixth and eighth kernels

**Computer-assisted research draft.** The proposed degree exclusions at the 26 exponents below use a higher version of [the fourth descent](ninth.md). The examples include 149 and 193, where the previous two weight rows leave a single nonempty pattern each. At 311 a third row still leaves a pattern and the fourth row is used. No one has independently reviewed this argument. The [Lean certificates](HigherCertificates.lean) cover the finite bounds once the reduced weight matrices are given.

## Notation and hypotheses

Take $p\ge149$, $P=p-1=2g$ and the fields and eigenuniformizer $\pi$ of [the fourth comparison](ninth.md#statement-and-conventions). Take $r=2$, checked wild. Write $d=6$ for the kernel length except at 311 where $d=8$. All calculations in power classes or of logarithm digits are modulo $p$ unless the precision is specified. Let $J$ be the [exceptional depths](irregular-four.md), empty at regular primes. In every use,
$$
 12\le j\le P-14\ (j\in J),\qquad
 P-k-3\ne j+1\quad (j\in J,\ k\in J\cup\{2,4,6,8\}).
$$
At 311 we also use this with $k=10$, where $J=\{18\}$. The program checks the nonzero regulator values for every exceptional depth, so the previous depth bounds apply, including the global divisions at indices 4 and 6. In particular there is no odd virtual unit class at any output character of the even evaluations below. Here and throughout, unit statements use the valuation exclusion at the place above $p$ by character. At the irregular primes we use the same class-group results as [the irregular calculation](irregular-four.md#where-divisibility-can-change).

Use the notation $T_i$ for compatible torsion generators with $\pi^* T_i=T_{i-1}$, where $\pi^*=-\pi$. Pick eigenvectors of characters $1-i$ for a fixed complement to the $p$-group over $K$. Denote by $\kappa_j$ evaluation at the function defined by $pT_j$. Thus $\kappa_j(\pi^i y)=\kappa_{j-i}(y)$ for $i<j$, and zero for $i\ge j$. We use character $-k$ for $y$, where $k=2,4,6$. The second evaluation vanishes on such global $y$ by the [two-step argument](six.md#a-two-step-descent-on-small-disks).

## The Galois action

On the $d$th kernel the action of $\sigma\in G_K$ is
$$
 \exp\left(\sum_{a=2,4,\ldots,d-2}\chi_{U_a}(\sigma)(-\pi)^{a+1}\right)
       \bmod \pi^d. \tag{15}
$$
The Tate module has rank one over $\mathcal O_F$. The action is trivial modulo $\pi^3$ by rationality of the third kernel. The logarithm of the action is anti-invariant under the Rosati involution modulo $\pi^d$, since the cyclotomic multiplier is one modulo $p$. Indeed the Weil pairing gives the product of the scalar and its conjugate equal to that multiplier. Thus only odd powers occur in the logarithm. The exponential in (15) is truncated. The only term past the linear terms is $\chi_{U_2}^2\pi^6/2$ at $d=8$. Each Kummer class $U_a$ has character $-a$ by conjugation and is represented by a real unit by good reduction and the class-group hypotheses. Write $u_a$ for its log coefficient at $P-a$.

We compute these constants at a split prime $q$ with the power digit $l$ and basis $e_i$ of [the irregular calculation](irregular-four.md#two-families-of-symbols). Let $s_i$ be the log coefficient of $e_i$ at $i$. With $L(t)=l(t)+r l(1-t)$ we have
$$
 u_a=\frac{s_{P-a}}{l(e_{P-a})}\frac{1}{(a+1)!}
 \sum_{t\ne0,1} L(t)^{a+1}. \tag{16}
$$
Indeed Frobenius on the quotient acts by $-\sum_{t\ne0,1}\zeta^{L(t)}$. For a derivation, compose with the $b$th power of the deck transformation. On each nonbranch fiber above a rational $t$ the fixed point count is $p$ or zero according as $b+L(t)=0$ or not. Adding the three branch points, the trace formula gives the field trace of $\zeta^b$ times this Jacobi sum, with the indicated minus sign. As the powers of $\zeta$ span the coefficient field, this identifies the endomorphism on the rank-one Tate module at $p\ne q$. Up to degree seven $\zeta$ is the truncated exponential of $\pi$, since the corresponding truncated log has character one and leading term $\pi$. The odd powers in (15) all have the minus sign. Even coefficients give checks on (15), including the coefficient at degree six for 311. The program checks all moment identities in range and the nonzero denominators and $u_a$. The classes are independent even locally, since their characters are distinct.

## Global evaluation and the quadratic term

Here are details of how to apply the commutator calculation at higher levels. Take the Kummer cocycle of $y$ for multiplication by $p$ and pair it with $T_i$ using the Weil pairing, with values written as exponents of $\zeta$. Call the resulting cochain $f_i(\sigma)$. Use the common orientation of the pairing for which on the field of definition of $T_i$ this computes $\kappa_i$ by the evaluation formula. One can take an ordinary point representative modulo $p$ in the completed module. Changing the $p$-division point adds a coboundary before pairing. In particular
$$
 f_i(\sigma\tau)-f_i(\sigma)-f_i(\tau)
 =\langle c_y(\tau),(\sigma^{-1}-1)T_i\rangle ,
$$
where $c_y$ is the Kummer cocycle. The first three cochains are characters, and $f_2=0$ as an actual homomorphism. Therefore $f_5$ is also a character, since its only possible error is $-\chi_{U_2}(\sigma) f_2(\tau)$. Its restriction to $K(\sqrt[p]{U_2})$ agrees with the fifth evaluation. It is unramified outside $p$ by good reduction. Project this character to the power-class character $-k-4$ and denote the class by $A_5$. This does not change its restriction there since the latter is already in the indicated character. The only possible difference is a multiple of $U_2$. Put $A_1=\kappa_1(y)$ and $A_3=\kappa_3(y)$ as well. These $A_i$ are real unit classes of character $1-k-i$. Here the notation $A_i$ is local to this section and differs from the coordinates of the reference vector $A$.

For even $n\le d$ the quadratic contribution in the cochain formula can occur only for $n=8$ and multiplies $f_2=0$. The commutator paired with $T_n$ is consequently given by minus the alternating form associated to
$$
 \sum_{a=2,4,\ldots,n-2} U_a\wedge A_{n-1-a}. \tag{17}
$$
When $f_5$ occurs it multiplies $\chi_{U_2}$, so the ambiguity just described has zero wedge. This argument calculates the commutator also on pairs of automorphisms both nontrivial on the torsion field. Restrict the cochain to the field adjoining the $p$th roots of all global real units. It is a character there invariant over $K$, since the right side of the cochain formula vanishes whenever one argument fixes those roots. In particular the proof of [equation (11)](ninth.md#the-global-comparison) applies with (17) as boundary. Its final odd character is $1-k-n$. This is neither one nor a class-group character by the hypotheses. All required boundary combinations are checked by row reduction.

## Local derivatives in the radical field

We justify that the local coefficients can be chosen consistently for different values of $k,n$. This also gives another way to carry out the disk calculation at the fourth kernel. Choose representatives $U_a=\exp(\tilde u_a\pi^{P-a})$ over $F$ lifting $u_a$, with $\tilde u_a\in\mathbb Z_p^\times$, and write $M=F(\alpha_a:a=2,4,\ldots,d-2)$ with $\alpha_a^p=U_a$. The same construction below can be performed in the smaller field for any earlier kernel. We use a complement acting by $\Delta$ and the characters on that complement.

For the analytic graph over the unramified field $F'$ in [the first construction](README.md#local-classes-with-prescribed-leading-logarithms) write $s_0$ for its endpoint unit. The unramified extension has degree at most two and is disjoint from $M/F$. For each $i\le d$ take an evaluation function for $T_i$ over the smallest kernel field required. On the closed disk write its restriction as a constant times a meromorphic $p$th power times a normalized analytic unit $H_i(Y)$, using Weierstrass preparation. As in [the two-step calculation](six.md#a-two-step-descent-on-small-disks), the derivative of $\log H_i$ has integral coefficients. Put
$$
 t_i=\operatorname{Tr}_{MF'/M}(s_0 H_i'(0)),\qquad
 A_{i-1}^*=\pi^{i-g-2}\operatorname{pr}_{g+2-i}t_i .
$$
These are new scalar coefficients, with $A_{i-1}^*$ invariant under the complement and of valuation at least $-g-1$. On the logarithm digit we work with antisymmetric $Y_j$ for every $2\le j\le 13$, using the same graph and endpoint unit. For $0\le b<n$, the projected log representing $\kappa_n(\pi^b Y_{k+b})=\kappa_{n-b}(Y_{k+b})$ modulo $p$th powers is
$$
 \pi^{P-k-n+1} A^*_{n-b-1}
 \quad\bmod\{v>P+1\}.
$$
Indeed the endpoint exponent is $g-k-b-1$, and the projection on the output is $1-k-n$. Terms of odd order at least three have valuation greater than $P+1$ since $3(g-14)>P+1$ and the denominator loss at order $l\ge p$ is at most $l-1$. Ratios of normalized units at these endpoints are in the domain of the exponential. Errors of valuation $>P+1$ exponentiate to $p$th powers. For $i=1$, $A_0^*$ is a unit by the first evaluation on the graph.

Write $A^*(T)=\sum_{i=1}^d A_{i-1}^* T^{i-1}$ modulo $T^d$. For $\sigma\in\operatorname{Gal}(M/F)$,
$$
 \sigma A^*(T)\equiv
 \exp\left(\sum_a \chi_{U_a}(\sigma)\pi^{a+1}T^{a+1}\right)A^*(T)
 \pmod{\{v\ge g-1\}} . \tag{18}
$$
To verify this, first transform the functions for $T_i$ by (15). The ratio to the product with the prescribed exponents is a constant times a $p$th power by the divisor identity. After removal of zeros and poles the remaining $p$th power is that of an analytic unit times a constant, so its normalized derivative contributes a multiple of $p$. Thus the transformation for $t_i$ is the same triangular combination modulo $\pi^P$. In projecting, an exponent term lowering the torsion index by $b$ has coefficient transforming under conjugation by character $b$ on the Galois group. In the sum for $\sigma\operatorname{pr}_{g+2-i}$ the multiplier from $\delta^{-1}\sigma\delta$ is $\chi(\delta)^{-b}$. This gives exactly the projection $g+2-i+b$ on $t_{i-b}$. Multiplication by $\pi^{i-g-2}$ now gives (18), with a plus sign since $-\pi$ lowers the torsion index.

### Removing the radical dependence

Define, for each $a$ used in (15),
$$
 c_a=\frac{1-U_a}{p}\sum_{i=1}^{p-1}\frac{i}{1-\zeta^i\alpha_a},
 \qquad \Psi_a=-\pi^{a+1}\operatorname{pr}_{-a-1} c_a .
$$
Since $v(1-\zeta^i\alpha_a)=1-(a+1)/p$, the $\Psi_a$ are integral. If $\sigma\alpha_a=\zeta\alpha_a$ then $(\sigma-1)c_a=-1+(1-U_a)/(1-\alpha_a)$. Telescoping and projecting as in (18) gives
$$
 (\sigma-1)\Psi_a\equiv\pi^{a+1}\chi_{U_a}(\sigma)\bmod \pi^P
$$
for every $\sigma$. Consequently
$$
 H^*(T)=\exp\left(-\sum_a\Psi_a T^{a+1}\right) A^*(T)
$$
is invariant modulo valuation $g-1$. Indeed the error of valuation $P$ from the exponential multiplies coefficients of valuation at least $-g-1$. All exponential coefficients here have denominators prime to $p$.

There is an elementary descent estimate with ample precision. The element
$$
 \theta=\prod_a \left(\frac1p\sum_{i=0}^{p-1}\alpha_a^i\right)
$$
has trace one by independence of the radicals and valuation greater than $-\sum_a(a+1)\ge-15$ by geometric summation. For each coefficient $x$ of $H^*$, the difference $\operatorname{Tr}_{M/F}(\theta x)-x$ has valuation at least $g-16$. Project the trace to the trivial character since $x$ is invariant under the complement. The approximation belongs to $\mathbb Q_p$ and has valuation greater than $-P$, hence lies in $\mathbb Z_p$. We get
$$
 A^*(T)\equiv h_*(T)\exp\left(\sum_a\Psi_a T^{a+1}\right)
 \pmod{T^d,\ \{v\ge g-16\}},
 \qquad h_*(T)\in\mathbb Z_p[T].
$$
The constant term of $h_*$ is a unit. Let $h_i$ be its coefficients divided by that constant and reduced modulo $p$, so $h_0=1$. The same coefficients modulo $p$ work in any of the smaller fields since they approximate the same entries to positive valuation. For every index used below the factor $\pi^{P-k-n+1}$ raises the error above $P+1$.

### Reading the coefficients

For a digit $z$ beginning at $k$ put
$$
 L_j(z;k)=\sum_{i=0}^j h_i z_{k+j-i}.
$$
Use the divided classes with $z=D,A,R$ at $k=2,4,6$ respectively, as in [the fourth comparison](ninth.md#from-the-two-comparisons-to-a-slope). Division in the free module gives the combination of $\pi^b Y_{k+b}$ with coefficients $z_{k+b}$ modulo $\pi^d$ up to a common unit. Indeed the omitted higher terms have at least $d$ further powers. Terms below $k$ gain an extra period in depth, and the removed local direction has depth at least $g-1$. The class at $k=2$ agrees modulo $\pi^d$ with a global torsion class because the digit is that of the deep local direction. At $k=4,6$ choose the global lifts in the indicated characters, which have no torsion ambiguity.

In the following comparison divide out the common unit, including the leading constant of $h_*$. By the first three evaluations the local log coefficients for $A_1,A_3$ are $L_0,L_2$ at their respective indices $P-k,P-k-2$. We also have $L_1=0$ by vanishing of the second evaluation. For $A_5$ we use the fifth kernel field $F(\alpha_2)$. In the matrix exponential the only correction for this evaluation is $\Psi_2 L_1=0$. Thus the evaluation there is represented by the base unit with coefficient $L_4$ at $P-k-4$. The restriction from $F$ to this smaller field is injective on that power-class character, since its kernel has character $-2$. This proves the same assertion for the descended character $A_5$ itself.

For each even $n\le d$ put $j=n-1$. The coefficient of $T^j$ after multiplication by the exponential is
$$
 L_j+\sum_{a=2,4,\ldots,j-1}\Psi_a L_{j-1-a}.
$$
The only omitted quadratic term is $\Psi_2^2 L_1/2$ when $j=7$, zero modulo $p$. This is the local counterpart of the cochain cancellation in (17). In particular the expression represents the log after multiplication by $\pi^{P-k-j}$ and by the common unit as above. Reducing the scalar coefficients modulo $p$ is legitimate by this valuation factor and integrality of the $\Psi_a$.

## The equations

Let $V_b$ be the global real unit of character $-b$ normalized to have local coefficient one, so $V_b=e_{P-b}/s_{P-b}$. These exist for the small indices in use since $J$ starts above them. For even $a,b$ in use put $m=P-a-b$ and let $b_{a,b}$ be the analytic functional $\mathcal R_m$ of a projected symbol combination with boundary $V_a\wedge V_b$. To compute it use the same row reduction as in [the two-family calculation](irregular-four.md#two-families-of-symbols), including the sign from the ordering of the exterior coordinates. Use zero when $a=b$ and antisymmetry for reversed pairs. Set
$$
 C(a,b)=m/2-(P-a)+m b_{a,b}.
$$
Thus $C(a,b)+C(b,a)=1$ modulo $p$.

We claim that for every odd $1\le j<d$,
$$
 L_j(z;k)=\sum_{a=2,4,\ldots,j-1}
 u_a C(a,k+j-1-a) L_{j-1-a}(z;k). \tag{19}
$$
Here is the precise link between the radical terms and (17). Put $b=k+j-1-a$ so $m-1=P-k-j$. Use $H_0=\exp(\delta_0\pi^{P-b})$ for the local representative of the lower evaluation of character $-b$ with digit $\delta$, including the common unit. As in [the norm correction](ninth.md#a-local-correction-on-the-disk), let
$$
 c^p=1+(1-U_a)(H_0-1),\qquad
 \Sigma=[U_a/c^p]-[U_a] .
$$
Choose $c$ close to one. We have $v(c-1)\ge m$. The cyclic function of this difference is $d(\alpha_a/c)/d(\alpha_a)$, with $d(\cdot)$ denoting the cyclic product from that calculation. Its log agrees with $c_a\log H_0$ modulo valuation $>P+1$, since terms from degree two on have valuation at least $2(m-1)>P+1$ before denominator losses, with higher degrees controlled by $P v_p(l)\le l-1$. Its projection at $m-1$ is therefore $-\pi^{m-1}\Psi_a\delta_0$. This cancels exactly the indicated radical term in the evaluation.

The analytic function of $\Sigma$ is $u_a\delta((P-a)/m-1/2)$ by the same differential calculation as at $a=2$. The valuation of $1-U_a$ is now $P-a$ and the change in $\log U_a$ has leading term $-pu_a\delta\pi^m$. Globally use the symbol combination for $u_a\delta\, V_a\wedge V_b$. Summing over $a$ gives (17), whereas the difference between the local and global symbol sums has boundary zero locally. Apply [the cyclic comparison (10)](ninth.md#a-comparison-on-the-real-local-field) to that difference. The remaining base log coefficient is exactly the right hand side of (19), after dividing out the common unit. This proves the claim.

### Calibration and finite tests

The equations are linear in the unknown $h_i$ even with the right sides included. Take the two reference vectors $D,A$ and normalize $h_0=1$. We can put $h_{d-2}=0$ because the last two unknowns occur only as $h_{d-1}+s h_{d-2}$ when $z_{k+1}=s z_k$. This condition is known for both references and for the target by the earlier equations. The program checks consistency and full column rank after that normalization. Thus every target satisfies (19) with the computed coefficients. As a consistency test it also checks the ratios of the first reference's even evaluations to the first evaluation against $u_{j+2}/u_2$ for $j=2$ and, at length eight, $j=4$. These extra numerical checks are not needed for uniqueness.

For each block compute $R$ by [the weighted disk calculation](residue-test.md) and remove the two reference directions as before. The weights are the left sides of (19) minus the right sides, at $k=6$. Each row must vanish on the actual line multiplicities. At 311 they give, in order of increasing $j$, the following matrix with degrees divided by six in the first row.

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|---:|---:|---:|---:|---:|---:|---:|
| Cost | 1 | 1 | 1 | 1 | 3 | 6 | 38 |
| $j=1$ | 37 | 146 | 97 | 94 | 214 | 9 | 25 |
| $j=3$ | 215 | 64 | 260 | 271 | 247 | 54 | 133 |
| $j=5$ | 244 | 6 | 186 | 141 | 132 | 186 | 38 |
| $j=7$ | 6 | 241 | 30 | 107 | 109 | 299 | 141 |

Under the bound of 50 cost units the first two equations leave 23 nonempty patterns. The third leaves $(6,7,7,0,7,0,0)$ of cost 41. The last gives residue 208 on it. The all-ones pattern of cost 51 is the positive control.

## Finite results

The following table gives the proposed minimum, split prime, coefficients from (16), exceptional depths and nonzero jump tests at those depths. A dash means that the coefficient is unused or that there are no exceptional depths.

| $p$ | $D(p)$ | $q$ | $u_2$ | $u_4$ | $u_6$ | $J$ | Jump tests |
|---:|---:|---:|---:|---:|---:|:---|:---|
| 149 | 144 | 1193 | 25 | 140 | – | 18 | 16 |
| 193 | 186 | 773 | 128 | 43 | – | – | – |
| 311 | 306 | 1867 | 44 | 289 | 299 | 18 | 100 |
| 331 | 324 | 1987 | 122 | 15 | – | – | – |
| 349 | 342 | 3491 | 207 | 1 | – | – | – |
| 397 | 390 | 2383 | 323 | 42 | – | – | – |
| 401 | 396 | 3209 | 50 | 45 | – | 18 | 50 |
| 409 | 402 | 1637 | 366 | 109 | – | 282 | 311 |
| 419 | 414 | 839 | 207 | 411 | – | – | – |
| 421 | 414 | 4211 | 338 | 187 | – | 180 | 385 |
| 433 | 426 | 1733 | 254 | 208 | – | 66 | 110 |
| 457 | 450 | 13711 | 106 | 160 | – | – | – |
| 461 | 456 | 2767 | 283 | 393 | – | 264 | 6 |
| 463 | 456 | 5557 | 458 | 282 | – | 332 | 118 |
| 467 | 462 | 2803 | 366 | 331 | – | 372, 272 | 280, 454 |
| 487 | 480 | 1949 | 126 | 416 | – | – | – |
| 491 | 486 | 983 | 425 | 64 | – | 198, 154, 152 | 240, 305, 332 |
| 509 | 504 | 1019 | 150 | 336 | – | – | – |
| 523 | 516 | 5231 | 300 | 497 | – | 122 | 47 |
| 541 | 534 | 9739 | 11 | 132 | – | 454 | 472 |
| 547 | 540 | 5471 | 14 | 332 | – | 276, 60 | 386, 293 |
| 557 | 552 | 3343 | 555 | 215 | – | 334 | 98 |
| 577 | 570 | 2309 | 555 | 55 | – | 524 | 401 |
| 587 | 582 | 8219 | 155 | 213 | – | 496, 494 | 583, 237 |
| 593 | 588 | 1187 | 517 | 265 | – | 570 | 407 |
| 601 | 594 | 3607 | 333 | 133 | – | – | – |

In every row use [symmetry on specialization](../cyclotomic-reduction/irregular-symmetry.md) and [the standard-disk matrices](README.md#the-finite-rank-certificates). The ordinary matrix has full column rank, and for every large-cusp interval the designated columns give the required rank drop. Consequently at least one nonstandard block would occur in any smaller non-torsion orbit. The weight test excludes every such possibility. The residual polynomial on $X+Y+Z=0$ supplies the upper bound.

## Verification and limits

Run `python eleventh.py` with python-flint and a C++17 compiler. The [driver](eleventh.py) verifies both the input rows and the reduction to pivot multiplicities. Row-reduce the weight matrix with blocks as columns. If the rank is $l$, the first $l$ columns in the data here give the identity in the reduced nonzero rows. The driver checks that multiplying those rows by the original first $l$ columns reconstructs the original matrix. The remaining columns are negated, reordered in reverse for enumeration and padded to four coordinates with zeros. The pivot costs are the sizes of the corresponding blocks divided by six, padded with ones. A solution of the original congruences gives a solution in this convention with any unused pivot multiplicities set to zero.

From `notes/uniform-fermat/lean` run

```sh
lake env lean ../../fermat-minimum-degree/exponent-logarithms/Higher.lean
lake env lean ../../fermat-minimum-degree/exponent-logarithms/HigherCertificates.lean
```

[Higher.lean](Higher.lean) proves the scalar cancellations at the eighth kernel, the final normalization identity, the precision inequalities and the last residue at 311. [HigherCertificates.lean](HigherCertificates.lean) verifies the lower bounds for arbitrary multiplicities from the reduced data, using kernel computation. Below the cost bound every pivot multiplicity is less than $p$, so each must equal the computed residue. The driver checks every Lean input against its calculations. The global and local descent, the derivation of the weights and matrices, and the matrix computations are outside Lean. The equations in this note give a finite criterion with explicit hypotheses, and leave the general problem open.
