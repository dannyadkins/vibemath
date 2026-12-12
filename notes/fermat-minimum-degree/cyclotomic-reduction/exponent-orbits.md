# Permutation symmetry throughout the low-degree range at a regular exponent

The [simultaneous logarithm test](../exponent-logarithms/) treats divisors specializing entirely to the five standard points. Combined with the single-orbit calculation here, it gives a proof draft of the unrestricted minima at 29, 139 and 181.

Let $p\ge11$ be a regular prime and $F_p:X^p+Y^p+Z^p=0$. Reduce the conjugates of a rational effective divisor $D$ at a fixed embedding into $\overline{\mathbb Q}_p$, counting multiplicities after local projective normalization.

**Theorem (proof draft).** If $\deg D\le p-1$, its reduction away from the three coordinate cusps is invariant under all coordinate permutations. In particular it is a sum of full orbits under Frobenius and $S_3$. This includes the entire range of degrees relevant to the minimum. The result concerns the specialization of a divisor. It allows global points close to the cusps and to the pair of cube-root points. The argument uses regularity and no $abc$ or GRH assumption.

At **29**, the smallest degree of a point having at least one reduction outside those five standard geometric points is **24**. At **139** and **181** the analogous exact answers are **132** and **174**. Thus at each of these exponents a smaller non-torsion point would have to specialize entirely to the five standard points. This is one part of the question about the finite set of points of degree at most $p-2$. [Debarre–Klassen, §6](https://www.math.ens.psl.eu/~debarre/26.pdf) · [Tzermias, Question 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83103)

## Recovering one transposition

We may remove actual coordinate cusps from the divisor. For the transposition of $X,Y$, let $c$ be the geometric multiplicity reducing to $Z=0$. First assume $c\le(p-1)/2$. Write $K=\mathbb Q(\zeta_p)$ and normalize $v(p)=1$. For the primitive rational polynomial $Q(T)$ proportional to the conjugate product of $X+TY$ (use any affine normalization), the [cyclotomic norm argument](README.md#a-norm-in-the-fixed-cyclotomic-field) gives
$$
     Q(\zeta_p)/Q(\zeta_p^{-1})=\zeta_p^k\gamma^p,\qquad \gamma\in K^\times.
$$
Indeed away from $p$ each nonunit linear factor of $X^p+Y^p=-Z^p$ has valuation divisible by $p$ in the splitting field, whose extra ramification indices divide $(\deg D)!$. At $p$ the two valuations coincide. Regularity removes the ideal class obstruction; dividing a unit by its complex conjugate gives a root of unity. The element $\gamma$ is a unit at $p$. Its $p$th power modulo $p$ is scalar in $\mathbb F_p[T]/(T-1)^{p-1}$.

The cusp factors can be removed *before* reducing this quotient modulo $p$. For any of the $c$ embeddings at the cusp put $r=X/Y$, $z=Z/Y$. The completion of its residue field has ramification index $e\le c$, since all its embeddings contribute to this same rational residue point. We have $r=-1+u$ and $v(u),v(z)\ge1/e$. In $r^p+1=-z^p$ the first term of the binomial expansion has valuation $1+v(u)$, strictly smaller than all others because $v(u)>1/(p-1)$. Thus $v(u)=pv(z)-1\ge p/e-1\ge1+2/(p-1)$. Dividing $u$ by either $\zeta_p-1$ or $\zeta_p^{-1}-1$ leaves valuation at least $1+1/(p-1)$. Each cusp factor in the ratio therefore equals $-\zeta_p$ modulo $p$, in relative unit coordinates. Their product is a unit and may be canceled without loss of precision.

For the other factors, take their primitive polynomial over $\mathbb Z_p$ by the Gauss norm. The cluster is stable under the local Galois group, so this normalization exists. Its values at $\zeta_p^{\pm1}$ are units since its reduction has no root at one. Its reduced polynomial is proportional to $T^{c_X}R(T)$, where $c_X$ counts the cusp $X=0$, and $R$ is the monic product of $T-t$ over all noncuspidal reductions $t=-X/Y$. The cusp $Y=0$ gives a constant. In particular $R(0)R(1)\ne0$. These polynomial reductions follow by multiplying the locally normalized linear factors; at every place at least one coefficient of each is a unit. Cancel the cusp power of $T$ and evaluate at $T=1$ to fix the remaining scalar. We get, for some $h\in\mathbb Z$,
$$
       R(T)/R(T^{-1})\equiv T^h\pmod{(T-1)^{p-1}}.                     \tag{1}
$$

## Why the logarithmic derivative has few enough poles

The rational function
$$
   L(T)=\frac{R'(T)}{R(T)}-\frac{(R(T^{-1}))'}{R(T^{-1})}-\frac hT
$$
vanishes to order at least $p-2$ at one by (1). Every noncuspidal $t$ is a root of the reduction of
$$
           P_p(T)=\frac{T^p+(1-T)^p-1}{p}\in\mathbb Z[T].
$$
Indeed the third normalized coordinate $-Z/Y$ differs from $1-t$ by an element of valuation at least $1/e$ on reducing the original equation, with $e\le p-1$. In expanding its $p$th power the mixed terms disappear modulo the maximal ideal after division by $p$, as does the pure error term because $p/e>1$. Here one first performs the computation with the lifted coordinate $-X/Y$, then reduces. The roots of $P_p$ away from $0,1$ are stable under inversion by $T^pP_p(1/T)=-P_p(T)$.

Consequently $L$ has only simple poles, all among $0$ and the nonzero roots of $P_p$ other than one. There are at most $p-2$ possible poles in total: $P_p$ has degree $p-1$ and has both zero and one as roots. At infinity $L=O(1/T)$. On clearing these distinct poles its numerator thus has degree at most $p-3$. The zero of order $p-2$ forces $L=0$. At each noncuspidal $t$ its residue is the multiplicity at $t$ minus that at $t^{-1}$. These multiplicities are less than $p$, so they agree as integers. This proves invariance under the selected swap. The [Lean proof](ResidueRigidity.lean) checks the numerator degree argument and recovery of every simple-pole coefficient by evaluation.

At most one of the three cusp counts can exceed $(p-1)/2$. The other two give two distinct transpositions, generating $S_3$. This proves the theorem. The gain over the earlier half-degree bound comes from counting the possible poles in the *fixed* polynomial $P_p$, together with the cusp cancellation that preserves the full congruence (1).

## Computing the obstruction

Remove $T(T-1)(T^2-T+1)^b$ from $P_p$, with $b=1$ for $p\equiv5\bmod6$ and $b=2$ otherwise. For the exponents below the [finite certificate](exponent_orbits.py) verifies that the resulting polynomial has no standard root modulo $p$. Factor it there and group the irreducible factors using $t\mapsto1/t$ and $t\mapsto1-t$. A block of $k$ factors of common degree $f$ is an orbit of $kf$ geometric points. Each such orbit that occurs in a reduction contributes a positive multiple of $kf$, independently of the multiplicity of the factor in $P_p$. The other degrees in a reduction are consumed by cusps and by the cube-root pair, whose two multiplicities must agree.

| Regular exponent | Sizes of the nonstandard orbits |
|---:|---|
| 29 | 24 |
| 41 | 18, 18 |
| 89 | 36, 48 |
| 139 | 132 |
| 181 | 174 |

For a single orbit of size equal to the full residual degree, any root of the characteristic-zero residual polynomial gives a point on the distinguished line in precisely that degree. Its reduction is nonstandard by the coprimality check and monicity; the lower bound forces equality. The line point is non-torsion since the only complex roots on this line with both coordinates roots of unity are the removed quadratic pair. Torsion torus points outside the line cannot give a smaller degree here either, as the lower bound covered all torus points with a nonstandard reduction. Testing every regular prime through 400 gives this single-orbit conclusion exactly at $11,13,19,23,29,139,181$. At 41 and 89 the listed orbit sizes are lower bounds on degrees of points having some nonstandard reduction; attainability of the smaller size does not follow.

Run `python exponent_orbits.py` with python-flint and SymPy. In the pinned environment in ../thirteen/lean run `lake env lean ../../cyclotomic-reduction/ResidueRigidity.lean`. The cyclotomic and specialization arguments are manuscript proofs awaiting independent review.
