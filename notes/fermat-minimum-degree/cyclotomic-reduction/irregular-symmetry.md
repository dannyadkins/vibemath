# Coordinate symmetry at irregular Fermat exponents

Let $D$ be an effective divisor defined over $\mathbb Q$ on $X^p+Y^p+Z^p=0$, for $p\ge11$ prime. Reduce all its geometric points at $p$, counting multiplicities, and discard the three cusps of the resulting line $X+Y+Z=0$. Write $\bar D^\circ$ for this divisor. The following are proof drafts for this specialization. They use the classical cyclotomic class group criterion and finite arithmetic. They require no uniform $abc$ input.

1. For every prime $11\le p\le1013$ and $\deg D\le p-1$, the divisor $\bar D^\circ$ is invariant under all coordinate permutations.
2. For every prime $11\le p<2^{31}$ the same conclusion holds for $\deg D\le\min(64,p-1)$, using the published Hart–Harvey–Ong table of irregular indices.
3. Independently of a table, let $r\ge1$ be the index of irregularity of $p$. The same conclusion holds in degree $d\le p-1$ if $p>2dr(3r+4)+r^2+r+3$. For $r=1$ it suffices that $p>12d+5$. For $r=0$ the earlier proof covers every $d\le p-1$. [Regular exponents](exponent-orbits.md)

In particular, consider closed points with at least one conjugate reducing outside the three cusps and the two geometric cube-root points. At the irregular exponents below the least degree in this class and the residue degrees of all primes above $p$ for any minimizer are as follows.

| Exponent | Least degree with some nonstandard reduction | Residue degrees | Independent moment rows used |
|---:|---:|:---|:---|
| 37 | 30 | 15, 15 | 3, 7 |
| 67 | 60 | 30, 30 | 3, 5 |
| 293 | 288 | 144, 144 | 3 |

The distinguished line supplies a point in each case. A point specializing entirely to the five standard points could have smaller degree. Even a smooth residue point can admit multiple local lifts.

## Odd moments for a coordinate transposition

Remove any characteristic-zero cusp components of $D$ first. Their reductions are cusps. For the swap $X,Y$, assume the total multiplicity at $Z=0$ is at most $(p-1)/2$. At most one of the three cusp counts exceeds this bound, so proving invariance for the two other transpositions suffices. Put $t=Y/(X+Y)$ on the noncuspidal reductions and write $m_t$ for their multiplicities, extended by zero. The swap takes $t$ to $1-t$. Every such $t$ satisfies
$$
P_p(t)=0,\qquad P_p(T)=\big(T^p+(1-T)^p-1\big)/p\bmod p .
$$
Indeed normalize by $-Z$ and lift the reduced coordinate. The complementary coordinate differs from $1-t$ by an error of positive valuation at least $1/e$, where $e\le p-1$ is the local ramification index. Raising to the $p$th power and dividing the difference by $p$ leaves positive valuation, including the pure error term.

Let $K_1(t)=t$ and $K_{j+1}=t(1-t)K_j'$. For odd $3\le j\le p-2$,
$$
p\nmid\operatorname{num}(B_{p-j})\quad\Longrightarrow\quad \sum_t m_t K_j(t)=0. \tag{1}
$$
Here is how the class group and the cusp restriction enter simultaneously. For the primitive rational polynomial $Q(U)$ proportional to $\prod (X_i+U Y_i)$, the ratio $Q(\zeta_p)/Q(\zeta_p^{-1})$ generates a $p$th power ideal. Taking the $j$th cyclotomic character kills its class modulo $p$th powers when the Bernoulli numerator in (1) is nonzero modulo $p$. This follows from Herbrand's theorem on the class group and the fact that odd global units modulo $p$th powers have only the first character. The construction and the valuation argument are given in the [character calculation](README.md#character-tests-at-irregular-primes). [Ribet, introduction](https://math.berkeley.edu/~ribet/Articles/invent_34.pdf)

In the local ring modulo $p$, set $U=e^h\bmod h^{p-1}$. The coefficient of $h^j$ in the logarithm of a unit divided by its constant term transforms by the $j$th character and vanishes on $p$th powers. All denominators occurring in these truncated operations are units. The factors belonging to $Z=0$ each contribute $-\zeta_p$ to the ratio modulo $p$, by [cusp cancellation](exponent-orbits.md#recovering-one-transposition). The remaining factors may be reduced together using a primitive local polynomial. The cusps at $t=0,1$ contribute only to the linear coefficient. For a torus factor $\log(1-t+t e^h)$ the $j$th derivative at zero is $K_j(t)$. In the ratio, odd derivatives are doubled. This proves (1). The identity
$$
\log(t+(1-t)e^h)=h+\log(1-t+t e^{-h})
$$
gives $K_j(1-t)=-K_j(t)$ for odd $j\ge3$.

## Reconstruction in finite characteristic

Factor $P_p$ over $\mathbb F_p$ and group the monic noncuspidal irreducibles under reflection $t\mapsto1-t$. Multiplicities in $\bar D^\circ$ are constant on each Frobenius orbit. Each pair of distinct reflected factors contributes one unknown, the difference of their two multiplicities. The row in (1) has entry $\operatorname{Tr}_{\mathbb F_{p^f}/\mathbb F_p} K_j(t)$ for a root of the chosen factor of degree $f$. A self-reflected factor contributes zero. Full column rank forces each difference to vanish in $\mathbb F_p$, hence in $\mathbb Z$ since $d<p$. This proves reflection invariance.

The finite verifier uses exact Bernoulli numerators and obtains power traces from $f-U(\phi^*)'/\phi^*$ for the reversed monic polynomial $\phi^*(U)=U^f\phi(1/U)$. It verifies full column rank at all 166 prime exponents through 1013. At most 16 rows are needed and none has index exceeding 33. Taking the additional action of $t\mapsto1/t$ joins the irreducible factors into orbits of Frobenius and $S_3$. At 37, 67 and 293 the nonstandard part is a single orbit of the size in the table. The code checks the two irreducible factors, their product with the standard factors, and the absence of a multiple or standard residual root at these exponents.

The orbit size bounds the degree of every point with any such reduction. A root of the monic characteristic-zero residual polynomial gives a point on $X+Y+Z=0$, and all of its reductions are nonstandard by coprimality. The residual polynomial has degree equal to the lower bound, so is irreducible over $\mathbb Q$ and realizes the bound. Both coordinates of a torsion point on this line would be on the complex unit circle and sum to one in the affine chart, which gives the removed quadratic pair. At equality each geometric residue occurs once. A place with ramification index $e$ and coordinate residue degree $f_0$ inside its residue field of degree $f$ contributes $ef/f_0$ copies of each of its coordinate residues. Thus each of the two disjoint Frobenius orbits comes from exactly one unramified place of the indicated residue degree. [Trace and orbit certificate](irregular_orbits.py)

## Recovery with one missing moment

Write $u=t(1-t)$ and $v=1-2t$. Then $K_{2l+3}=uvP_l(u)$ with $P_0=1$. Two applications of the derivative recurrence give
$$
H=(1-6u)P_l+u(1-4u)P_l',\qquad P_{l+1}=(uH)' .
$$
The leading coefficient of $P_l$ is $(-1)^l(2l+2)!/2$. For each unordered reflected pair of unequal multiplicities choose one $t$, and assign its node $u$ the weight $(m_t-m_{1-t})uv$. These weights are nonzero and their nodes distinct. There are at most $d$ nodes because each pair uses at least one point of the divisor. The fixed point $t=1/2$ requires no test.

When $2d+1\le p-2$ and the indices $3,5,\ldots,2d+1$ are available, their triangular polynomials span every polynomial of degree below $d$. The Vandermonde determinant forces all the weights to vanish. More generally, suppose $4d+3\le p-2$ and just one of the indices through $4d+3$ is missing, at $j=2a+3$. If its test value is zero we can use the same argument. Otherwise normalize by that value and compute the power moments $s_0,\ldots,s_{2d}$ recursively from
$$
\sum_{b=0}^l [u^b]P_l\ s_b = \mathbf 1_{l=a}.
$$
Each diagonal coefficient is invertible. A measure on at most $d$ nodes has singular $(d+1)$-square Hankel matrix $(s_{i+j})$, by factoring it through the $d$ columns of a weighted Vandermonde matrix. Hence a nonzero determinant rules out a nonzero missing value. [Lean proof of both rank arguments](OrbitMoments.lean)

Use the preceding Frobenius test through 1013 and put $d=64$ for the larger primes. Among primes above 1013 in the Hart–Harvey–Ong table, exactly 73 have a missing index through 129. At each, exactly one index through 259 is missing and the computed determinant of size 65 is nonzero. Smaller divisors already have at most 64 nodes. The verifier streams the authors' table, checks its record count and published digest, and computes each determinant over the corresponding prime field. [Hart, Harvey and Ong](https://arxiv.org/abs/1605.02398) · [Authors' data](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2) · [Verification script](bounded_moments.py)

## A bound in terms of the index of irregularity

Work over $k=\overline{\mathbb F}_p$. Set $T=e^h$, $\partial=T\,d/dT$, and use the odd difference
$$
S(h)=\sum_t m_t\big(\log(1-t+t e^h)-\log(t+(1-t)e^h)\big)
$$
through degree $p-2$. By (1) it consists only of a linear term and terms $c_jh^j$ at the $r$ irregular odd indices $j$. Twice differentiating gives a rational function $R(T)$, obtained by applying $\partial$ twice to the logarithms of the affine factors in $T$. More precisely its Taylor expansion satisfies
$$
 R(e^h)=\sum_{j} j(j-1)c_j h^{j-2}+O(h^{p-3}).
$$
All differentiations of expansions below take place below degree $p$. A nonsymmetric pair gives an actual pole $a=-(1-t)/t$, of order two, since its signed multiplicity has absolute value strictly between zero and $p$. Every pole is of this type. There are $s\le2d$ poles. None is $0$ or $1$ and $R$ is regular at infinity.

For $r=1$ put $m=j-2$. The rational function
$$
 I=mR\partial^2R-(m-1)(\partial R)^2
$$
vanishes to order at least $p-5$ at $T=1$, since the expression vanishes identically on a monomial $ch^m$. At a pole put $z=(T-a)/a$, so $R=Cz^{-2}+\cdots$ and $\partial=(1+z)d/dz$. The order-six coefficient of $I$ is $2(m+2)C^2\ne0$. Its total pole order is at most $6s\le12d$. The bound $p>12d+5$ is incompatible with these orders. This proves the claim for one irregular index, regardless of the position of that index.

For arbitrary $r\ge1$, put $\mathcal P(X)=\prod_j(X-(j-2))$. For $0\le i\le r$ expand $\mathcal P(X+i)=\sum_k c_{ik} X^{\underline{k}}$ in falling factorials. Set
$$
 E_i(H,T)=\sum_{k=0}^r c_{ik} H^k \partial^{i+k}R(T).
$$
The assumed inequality on $p$ ensures $2r+2<p$ for $d\ge1$. The first polynomial kills each model monomial at $H=h$, since $h^k(d/dh)^k h^m=m^{\underline{k}}h^m$. The successive polynomials are obtained by applying $\partial+\partial_H$, by the falling-factorial translation identity. Equivalently each term on $h^m$ in $E_i$ has coefficient $m^{\underline i}\mathcal P(m)$. It follows that $E_i(h,e^h)=O(h^{p-3-i})$.

Suppose there is a pole $a$. Substitute $H=zV$ in $E_i$ and reduce $z^{2+i}E_i(zV,T)/C$ modulo $z$, obtaining a polynomial $F_i(V)$. Here $C$ is the leading coefficient of $R$ at $a$. The leading coefficient of $F_0$ in degree $r$ is $(-1)^r(r+1)!$, and $F_0(1)=\mathcal P(-2)=\prod_j(-j)\ne0$. Differentiating at fixed $H$ and then using $H=zV$ gives
$$
 F_{i+1}=(-2-i)F_i+(1-V)F_i'.
$$
The operator $L=(1-V)d/dV$ is diagonal on $(1-V)^k$ with eigenvalue $-k$. The polynomial $\prod_{k=1}^r(L+k)$ sends $F_0$ to the nonzero constant $r!F_0(1)$. This projection is proved in Lean in the coordinate $1-V$. Since $F_i$ is a monic operator of degree $i$ in $L$ applied to $F_0$, choose scalars $u_i$ with $\sum_i u_iF_i=1$. Put $G=\sum_i u_i z^i E_i$. The resultant in $H$ of $E_0$ and $G$, using padded degree $r$ for both, is nonzero in $k(T)$. Indeed after $H=zV$ and scaling each polynomial by $z^2/C$, their reductions are $F_0$ of full degree $r$ and the constant one. Their homogenizations have no common projective root, including at infinity.

Let $D_0(T)=\prod_a(T-a)$ over the $s$ poles. Clear $E_0$ by $D_0^{r+2}$ and $G$ by $D_0^{2r+2}$. Each derivative raises a finite pole order by at most one and is regular at infinity. The respective coefficient degrees after clearing are at most $s(r+2)$ and $s(2r+2)+r$, allowing for the extra $z^i$ in $G$. The nonzero cleared resultant therefore has degree at most $r[s(3r+4)+r]$. As both polynomials vanish at $H=h,T=e^h$ modulo $h^{p-3-r}$, their resultant does too, by its Bézout identity over $k[T]$. Since $e^h-1$ has leading term $h$, it has a zero of order at least $p-3-r$ at $T=1$. The two bounds contradict $p>2dr(3r+4)+r^2+r+3$. This proves the asserted symmetry.

## Reproduction

Run with assertions enabled and the existing python-flint dependency.

~~~sh
python irregular_orbits.py
python bounded_moments.py /path/to/twobillion.tar.bz2
~~~

In the pinned Lean environment under ../thirteen/lean run the following command.

~~~sh
lake env lean ../../cyclotomic-reduction/OrbitMoments.lean
~~~

Lean checks triangular reconstruction, Hankel singularity, the one-missing-value implication and the projection onto the constant coefficient. The cyclotomic descent, use of the published irregular-index table and differential resultant bound are manuscript or computer-assisted arguments.
