# Two more logarithm equations via a local direction and a second descent

**Proof draft.** Let $p$ be regular, $P=p-1=2g$, $g>14$, and work with one wild cyclic quotient in [the first calculation](README.md). Write $z_k$ for the coefficients of the leading digit of a rational logarithm in the ordered basis $(C_i i^k)_i$, $-1\le k\le g-2$. Use the [fourth equation](fourth.md) as well. All reductions and linear operations on the digit in this note are over $\mathbb F_p$. The exponent on an endomorphism of a point refers to multiplication in the cyclotomic ring. On a scalar it denotes ordinary exponentiation.

There is a computable local class $L$ of depth at least $g-1$ with integral logarithm. Write $D$ for its logarithm digit, normalized to have $D_2=1$. Use a block only when this normalization works. For the rational reference class $G$ from the sixth-root pair write $w$ for its logarithm digit, and put
$$
 v=w-w_2D,\qquad A=v/v_4,\qquad
 R=z-z_2D-(z_4-z_2D_4)A .
$$
Here $w_2,v_4$ must be nonzero and $D_{-1}=D_0=D_1=0$, $v_3=0$. The program checks these conditions or omits the extra rows. Multiplication of either reference digit by a common scalar does not affect $R$.

The two additional conditions are
$$
 R_5=0,\qquad R_7=A_5 R_6 . \tag{6}
$$
The first uses the absence of the odd depth five. The second uses the vanishing of an odd component of a **second** Kummer map. That calculation gives the same slope at depths four and six even when the two points have different primitive first-descent classes.

## A local class at depth at least $g-1$

Put $u=t_*(1-t_*)^r$, $q=(u^{p-1}-1)/p\bmod p$, and
$$
 B=2r q/(1+r)^3,\qquad \epsilon=B^g\in\{1,-1\}.
$$
On the graph from the first calculation take $v_{\rm curve}=u+\pi Y$, $t=t_*+\pi^g U$. Its reduction satisfies $\bar U^2=B$. Choose a lift $s$ of $\bar U$ in the unramified part of $F'/F$ (allow the unramified quadratic extension). Use exactly the first construction with $l=1$, moving from $0$ to $s$, tracing, projecting to $\chi^{-(g-1)}$, and multiplying by the endomorphism $\pi^{g-1}$. This defines $L$. At this radius an integration denominator contributes to the leading coefficient.

In detail put $Z=\pi Y/u$ and $V=\pi Y^p/u$. The right hand side $(v_{\rm curve}^p-u)/\pi^P$ equals
$$
 -u\,q_p(u)-u^p\sum_{j=1}^{P}\frac{\binom pj}{p}Z^j+u V,\qquad
 q_p(u)=(u^{p-1}-1)/p .
$$
Since $f''(t_*)/2=-u(1+r)^3/(2r)$, the simple-root equation for $U$ yields an integral series in $Z,V$ with unit constant. Reduce modulo $\pi$ and keep powers of $Z$ below $p$. After division by the same common unit times $C_i$ as in the first construction, the series for $\pi^{g-1}\eta_i/dY$ has reduction
$$
 (1+Z)^{i-1}
 \left(1+q^{-1}\sum_{j=1}^{P}(-1)^{j-1}Z^j/j-q^{-1}V\right)^{-1/2}.
$$
The common normalization takes the constant coefficient to one. This follows by substituting $U$ in the denominator and noting that $(1-t)^{-h_i}$ is constant modulo $\pi$. The negative half power denotes the unique formal branch with constant one.

A monomial $Z^a V^b$ has integrated index $n=1+a+pb$ and valuation at least $a+b-Pv_p(n)$. For fixed $n$ the minimum of $a+b$ is attained with $0\le a<p$. When $v_p(n)=h\ge1$ it is $P+n/p-1\ge P+p^{h-1}-1\ge hP$, with equality possible only at $n=p$ or $p^2$. In the latter case $a=b=P$. The coefficient of $V^P$ vanishes modulo $\pi$ as a series in $Z$ since $\binom{-1/2}{P}\equiv0\bmod p$. Thus only $n=1,p$ enter the digit. The estimates also give convergence on an open disk containing the closed unit disk, since the total degree is at least $(n-1)/p$.

For $n=p$, the integration factor is $\pi^P/p=-1$ and the ratio of endpoint powers is $\bar s^{p-1}=\epsilon$. As $\bar u^P=1$, the resulting vector, before changing basis and up to a common nonzero scalar, is
$$
 C_i i^{g-1}(1-\epsilon J_i),\qquad
 J_i=[Z^P](1+Z)^{i-1}
 \left(1+q^{-1}\sum_{j=1}^P(-1)^{j-1}Z^j/j\right)^g. \tag{7}
$$
For this coefficient one can replace $-1/2$ by $g$ because the binomial indices are below $p$. The leading scalar before projection contains $\bar s/\bar U=1$, so trace multiplies by the extension degree. The projection preserves the leading term, and the endomorphism supplies $i^{g-1}$ just as before. This proves (7) for either sign of $B^g$.

## Removing the two known directions

For a rational class $E$ with $\log E\in p^n\mathbb Z_p^g$, $n\ge1$, subtract an integer multiple of $p^n G$ so that the new digit modulo $D$ has zero coordinate four. Call the resulting **global** class $E'$. From $E'$ subtract an integer multiple of $p^n L$ to kill coordinate two, accounting for the normalization of $D$. The new digit is $R$. It vanishes through coordinate four by the first four equations and the reference checks.

Use the integral logarithm basis of the [first calculation](README.md#the-three-linear-constraints). For all $k\ne2$ from $0$ through $g-2$ the same evaluation of $1-t$ gives exact depth $k$ for $B_k$, since its character differs from the torsion character. The subtracted local term has depth at least $nP+g-1$. Thus if $R_5\ne0$, **$E'$ itself** has depth exactly $nP+5$, impossible by regularity. This proves the first equation of (6). In particular $E'$ has depth at least $nP+6$. Similarly $pG$ has depth at least $P+4$ and, after removing the local direction as above, its normalized digit is $A$.

## A two-step descent on small disks

Write $\rho$ for the deck transformation. Take $T_1$ represented by the divisor of $1-t$ divided by $p$, and $T_2$ a generator of the second kernel of $1-\rho$, in character $\chi^{-1}$. The latter exists by the rational third kernel over the cyclotomic field and projection to the indicated character. The first kernel is generated by $T_1$, which is nonzero as distinct points on a curve of positive genus are not equivalent. Choose a rational function $f_2$ over $K=\mathbb Q(\zeta_p)$ with divisor $p$ times a representative of $T_2$. The rational cusp permits rational representatives. One can also use [Tzermias, Theorem 2](https://doi.org/10.1023/A:1002461930939) before character projection.

Denote evaluation of $1-t$ and $f_2$ modulo $p$th powers by $\kappa_1,\kappa_2$, writing their targets additively. Weil reciprocity gives well-defined homomorphisms. For $\kappa_2$ the following facts are useful.

* On input of character $\chi^{-k}$ the output has character $\chi^{-k-1}$, since evaluation is equivariant in the two arguments, the point and the torsion class defining the function. All maps extend to the pro-$p$ completions.
* $\kappa_2(\pi y)=c\kappa_1(y)$ for one $c\in\mathbb F_p^\times$ and $\kappa_2(\pi^2 y)=0$. Indeed evaluation after applying $\rho$ uses pullback of the function, so the action on its torsion class is $\rho^{-1}$. The conjugate uniformizer takes $T_2$ to a nonzero multiple of $T_1$. This works for the completed ring by reducing the endomorphism modulo $p$.
* For $k=4,6$ the $\kappa_2$ image of a global point of character $\chi^{-k}$ is zero. Outside $p$ there is good reduction. On the smooth proper model the principal divisor of $f_2$ has horizontal multiplicities divisible by $p$ and vertical part a multiple of the whole special fiber. The latter cancels on a degree-zero divisor. Evaluating on disjoint representatives therefore gives valuations divisible by $p$ there, also after field norms. At the unique place above $p$ the valuation component has trivial character. By regularity the remaining virtual unit is a unit modulo $p$th powers. The only odd character of global units modulo $p$th powers is $\chi$, by complex conjugation and the roots of unity of $K$. This excludes $\chi^{-5}$ and $\chi^{-7}$.

We next show that in logarithm coordinates the two tests for $k=4,6$ have the same ratio. In the basis construction for $j=4,5,6,7$ take **half the difference between the two endpoints** $Y=\pm\pi^{g-j-1}s$ before tracing and projecting. Division by two is in the pro-$p$ completion. These classes $Y_j$ have exactly the same leading logarithms and first Kummer digits as before. Use $B_j=\pi^j Y_j$ throughout. The scalar in $\log B_j\bmod p$ multiplying the basis vector is common to these four $j$, since the endpoints, projection and substitution use the same $s$ and the same extension.

For the local Kummer evaluations of the unprojected classes, work on the graph in $Y$ over $F'$. On the closed unit disk the pullback of $f_2$ is a constant times a $p$th power of a meromorphic function times an analytic unit $h$ normalized by $h(0)=1$. Indeed its zeros and poles have multiplicities divisible by $p$ and occur in Galois-stable multisets. Remove them by monic polynomials and use Weierstrass preparation. Representatives can be moved to avoid the finitely many endpoints. Hence only the unit enters the log of the ratio modulo logs of $p$th powers. Its logarithmic derivative has integral coefficients, since a normalized unit on the closed disk and its inverse are integral. Write $\log h(Y)=\sum_{j\ge1} b_jY^j$. Then $v_\pi(b_j)\ge-Pv_p(j)$.

For $k=4,6$ put $h_k=g-k-1$ and $m_k=P-k-1=g+h_k$. After antisymmetrization only odd powers occur. All powers of degree $j\ge3$ have valuation at least $jh_k-Pv_p(j)>m_k$. For $j<p$ use $3h_k>m_k$ since $g>14$. For $j\ge p$ use $Pv_p(j)\le j-1$ and $h_k\ge8$. Thus the log of the normed evaluation through index $m_k$ is
$$
 \pi^{h_k}\operatorname{Tr}_{F'/F}(b_1s) .
$$
The coefficient after projection to character $\chi^{-k-1}$ and division by $\pi^{m_k}$ is independent of $k$. In fact in both cases it is the residue of $\pi^{-g}$ times the $\chi^g$ component of the same trace. This is well defined on the local power class. A unit raised to $p$ has logarithm divisible by $\pi^P$ since the logarithm on principal units is integral, and $m_k<P$. Projection on the input to $\chi^{-k}$ projects this evaluation to $\chi^{-k-1}$ by equivariance.

The corresponding coefficient of $\kappa_2(\pi Y_{k+1})$ is a **common nonzero number** for the two $k$. This follows from the second evaluation identity and the leading digit of $1-t$ at $Y_{k+1}$ in the first construction. Its valuation is $P-(k+1)=m_k$ and its leading scalar is independent of $k$ by the same endpoint calculation. Denote the two coefficients for $Y_k,\pi Y_{k+1}$ by $\alpha,\beta$ respectively, $\beta\ne0$.

## Applying the descent

Use $pG$ for $k=4$ and $E'$ for $k=6$, with the appropriate $n$ in each case. In the free quotient divide the class by $\pi^{nP+k}$. This is a global division by the [saturation argument](../twentynine/cyclotomic-depth.md) at a regular prime, applied in the completions. The resulting class has character $\chi^{-k}$ and lifts globally in this character. There is no ambiguity from torsion in these characters, since the local torsion has characters $0,-1,-2$.

Modulo $\pi^2$ after division only $Y_k$ and $\pi Y_{k+1}$ contribute. The removed local term has depth at least $g-1-k\ge2$ after division. The lower coordinates, already zero on the digit, have an extra factor $p$, and the remaining terms have depth at least two higher. This computation in the free quotient also computes $\kappa_2$ on the chosen lift. Indeed a difference in $\pi^2\overline M$ can be lifted in $\pi^2 M$ by projecting to $\chi^{-k}$ and using the absence of torsion in that character. Since the two leading logarithm scalars are equal, the coefficients in this two-term expansion are proportional to the two corresponding digit coordinates, with the same factor for both.

Global vanishing of $\kappa_2$ gives $\alpha+\beta A_5=0$ and $\alpha R_6+\beta R_7=0$. This proves the second equality in (6). In particular the slope in it is computed from the rational pair, with no explicit evaluation of $f_2$ required.

[The finite implementation](fourth.py) labels basis coordinate $k$ by Python index $k+1$. It checks the reference zeros, and as a consistency test checks $A_5=D_3$ in every block it uses. This last equality is checked numerically and is not required to identify the slope.

## Symmetry tests and degree 120 at exponent 127

Use the first new equation at 97, and both at 109, 113 and 127 in [the permutation test](permutation-descent.md). The respective numbers of positive multiplicity patterns are 1,065, 61, 39 and 20. For all four primes the ordinary three equations alone suffice for the [standard-disk test](README.md#the-finite-rank-certificates). All the results in this section are computer-assisted proof drafts.

There is one additional rank test at 113, for a single copy of the size-six block and $m=101$. In this case $c=m$, so all the remaining points are at the $X$ cusp. Stack the cycle comparison with the logarithm equations for the difference with the transposition of $Y,Z$. For the latter comparison one can divide the logarithm difference by $p$ even if it vanishes to higher order. The signed torus columns may be treated as independent in the two matrices. In the first cusp the comparison must use the **same** ordinary and correction scalars in both matrices. In the affine chart the transposition sends $(x,y)$ to $(-x/y,1/y)$. Its pullback sends $x^{a-1}y^{b-p}dx$ to $(-1)^a x^{a-1}y^{c'-p}dx$ with $c'=p-a-b$, by $x^p+y^p=1$. Thus for the swap use $(1-(-1)^a)X_a$ as the ordinary column and
$$
 \big((ra)^j-(-1)^a((-1-r)a)^j\big)X_a
$$
as the correction column. Deletion of the ordinary column at $m$ drops rank by one in the stacked matrix. The code permits additional columns of each cusp through $c-m$ for the second comparison if needed, to absorb any discrepancy between the $X$ digit and the $X$ minus $Z$ digit at low orders. In the only use here $c-m=0$.

At 127 the degree bound to exclude is 119. There are two nonstandard orbits of sizes 6 and 114. The cycle and swap tests imply full permutation symmetry. Hence the quotient divisor has degree at most 19. Apply [the binary obstruction](permutation-descent.md#the-binary-tests) with $q=2$ and $f=7$. The nine representatives for the power digits are $1,3,5,7,9,11,13,19,21$. Use the inverse exponent on the line except in degrees 7 and 14, where the Newton-sum calculation gives 33 and 1,288 places outside the centers. There are nine incomplete places of degree seven losing one digit each. Include one or **two** such places allowing repetitions, adding every full vector of the remaining degree and omitting the union of missing indices in the comparisons. Three such places exceed the degree bound. The numbers of full signatures in degrees 14 through 19 are $31877,63627,127127,254127,508127,1016127$. None of the 1,331 patterns passes. This proves the proposed **$D(127)=120$** by the matching distinguished-line upper bound. At 97, 109 and 113 this section proves symmetry only. The [fourth descent draft](ninth.md) treats the minimum at those exponents.

## Reproduction

Here run `python certificate.py`, `python permutations.py` and `python binary.py` with python-flint and assertions enabled. The programs use [the additional rows](fourth.py) in the permutation test only. From `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Six.lean`. [Lean](Six.lean) checks the exceptional integration indices, the endpoint estimate and elimination of the common coefficient. The analytic geometry, descent and enumeration remain manuscript and computer-assisted arguments requiring independent review.
