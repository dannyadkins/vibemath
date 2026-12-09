# The sextic Fermat points at exponents eleven and thirteen

**Computer-assisted theorem draft.** For each of $p=11,13$, there is exactly one closed point of degree six on $F_p:X^p+Y^p+Z^p=0$ over $\mathbb Q$. Its six geometric points lie on $X+Y+Z=0$ and form one permutation orbit. These conclusions use published rank bounds and, at thirteen, the preceding [symmetric-power calculation](../thirteen/sextic-orbits.md). Both are unconditional. At eleven, Tzermias proved the orbit statement and bounded the number of geometric sextic points by 84. Here the count is six. [Tzermias, Theorem 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82157)

The fields can be named explicitly. Using the order $p=11,13$, they are the splitting fields of $z^3+z-1$ and $z^3+2z-2$. In the chart $b=c$ the three coordinates are exactly the roots of these cubics, and scaling a projective triple by $b/c$ recovers this normalization over its field of definition. The first cubic is irreducible modulo two, the second Eisenstein at two. Their discriminants are $-31$ and $-140$, respectively, so both splitting fields have Galois group $S_3$. The six orderings give the six conjugate projective points in each case.

At 29 the same interpolation argument gives $\#(F_{29}/S_3)(\mathbb Q)\le7$ unconditionally. Under the odd class-number hypothesis in the [degree-six descent](../twentynine/README.md), at most five sextic closed points occur. Their existence is open here.

## The integral quotient at two

Write $Y_p=F_p/S_3$ and $N_p(s,b,c)=X^p+Y^p+Z^p$ in elementary symmetric functions of weights $1,2,3$. The projective weighted hypersurface $N_p=0$ has generic fiber $Y_p$. On the chart $s=1$, a point records exactly the cubic with the three normalized coordinates as roots. The projective map is finite and its geometric fibers are unordered triples up to homothety. Here and below we use the coarse weighted projective scheme.

This equation gives a smooth proper model over $\mathbb Z_2$ for the exponents in this note. Flatness follows, for example, by reducing powers of $s$ using the monic homogeneous equation. In characteristic two the affine cone away from its vertex has nonzero gradient. Indeed any point lifts over the algebraic closure to three roots, and a zero gradient would give a zero gradient of the Fermat equation by the chain rule. At $s\ne0$ fix $s=1$. At $bc\ne0$ fix $c/b=1$ to get the ordinary chart $(s,u,u)$ with $u$ invertible. These are genuine slices by a weight-one unit.

At $C=(0,1,0)$ use the cover $b=1$ and solve for $c$ as a power series in $s$. The coefficient $N_c(C)=\pm p$ is a unit. The stabilizer $\mu_2$ acts with weight one on $s$, so the coarse formal coordinate is $s^2$. At $W=(0,0,1)$ use $c=1$. For $p=11,29$, solve for $b$ and take $s^3$ as coarse coordinate. For $p=13$, solve for $s$ and take $b^3$. The corresponding partial derivatives are $\pm p$ at the origin. These invariant-ring computations work integrally even for $\mu_2$: invariants in a ring graded modulo two are its degree-zero piece, and the formal power series fixed by the action are exactly the even powers of $s$. More explicitly, the degree-zero chart in the localization at $b$ identifies with the weight-zero-modulo-two part after setting $b=1$. The description at $c$ is identical with modulus three. Formal completion gives $\mathbb Z_2[[s^2]]$ or its cubic analogue. Thus each rational residue point has a whole disk of lifts with its indicated coarse parameter.

A rational point of $Y_p$ with $s=0$ is $C$, $W$, or on the chart $b=c=u\ne0$. At eleven the third point $L$ has $u=1$, and at thirteen it has $u=2$. Indeed $N_{11}(0,b,c)=11bc(b^3-c^2)$ and $N_{13}(0,b,c)=13b^2c(2c^2-b^3)$. The fiber above $L$ is the known sextic on the distinguished line at each exponent. The factorization or the lower-degree classifications show it is a single closed point. At thirteen $b^3/c^2=2$ specializes to zero in the cube-root chart, so $W,L$ share a residue disk.

## Eleven: exclude a second point in each disk

The genus-five Jacobian $J$ of $Y_{11}$ has rational rank one by Tzermias. The three residue points at two are exactly the distinct reductions of $C,W,L$, by the Newton equation. Use their coarse coordinates $t=s^2,s^3,s$ in the charts just described, each centered at its rational point. Let $K_i$ be the kernel of reduction of $J(\mathbb Z_2)$ modulo $2^i$. Formal group coordinates identify $K_i/K_{i+1}$ with its tangent space over $\mathbb F_2$. Doubling takes $K_1$ into $K_2$. For $i\ge2$ it takes any nonzero digit to the identical digit at depth $i+1$, by the integral power series $[2](z)=2z+O(z^2)$. In particular $K_2$ is torsion-free (odd multiples preserve an initial nonzero digit), so $K_2\cap J(\mathbb Q)$ is cyclic.

Set $B=22[W-C]$. The test below gives $B\in K_2\setminus K_3$. Consequently every nonzero element of the rational subgroup in $K_2$ has the same first nonzero digit as $B$, comparing the tangent spaces at the respective depths. In fact $B$ is an odd multiple of a generator of the subgroup. This argument requires no globally saturated Mordell–Weil generator.

For a disk centered at $P=C,W,L$ denote by $P_u$ the lift modulo eight with $t=u$, and set $D_u=[P_u-P]$. The [Riemann–Roch certificate](eleven.py) gives the following results in $J(\mathbb Z/8)$. The first line separately checks membership of $B$ in $K_2$.

| Test | Result |
|---|---|
| $11[W-C]$ modulo two, then four | zero, nonzero |
| $B$ modulo four, then eight | zero, nonzero |
| $2D_u$ and $2D_u+B$ at $u=2,6$, in each disk | both nonzero |
| $D_4$ and $D_4+B$, in each disk | both nonzero |

If a second rational lift has $v_2(t)=1$, its doubled difference lies in $K_2$ and the first pair of exclusions rules out both allowable digits. If $v_2(t)=i\ge2$, the depth-$i$ digit of the difference is the derivative of the Abel map in coordinate $t$, since higher terms have valuation at least $2i$. It equals the digit of $D_4$ at depth two. The second pair of exclusions proves that this digit is nonzero and different from that of $B$. Thus $Y_{11}(\mathbb Q)=\{C,W,L\}$.

### Verifying the divisor classes

The section $s^6$ of $\mathcal O(6)$ has zero divisor $3C+2W+6L$. For a test $m(W-C)+d(P_u-P)$, multiply by the denominator $s^{6h}$ with $h$ large enough to make all required zero multiplicities nonnegative. The numerator section has weight $6h$ with basis $s^a b^i c^j$, $a+2i+3j=6h$, $0\le a<11$. Monic division by $N_{11}$ gives independence in the graded ring. These sections remain independent on the special fiber since its homogeneous ideal is $(N_{11})$. Their count is $11h-4$ in every test, the Riemann–Roch dimension for degree $11h>2g-2$. They consequently form an integral basis, also after reduction modulo four or eight, by cohomology and base change.

The rows impose the zeros of the numerator at the three disks in their coarse parameters. If the imposed zeros include both $a$ copies of the center and $d$ copies of a displacement in the same disk, first divide by $t^a$ after imposing the initial $a$ zeros. Set the first $d$ coefficients of the translated quotient at $t=u$ equal to zero. This imposes the product of the two local equations even over a ring with nilpotents. The code expands the dependent coordinate by implicit Newton iteration. At the two axes a weight-$6h$ section is invariant, and only powers divisible by the stabilizer order occur in the cover parameter.

A primitive solution of this matrix problem gives a section with the required divisor. After removing the imposed zeros its reduction is a nonzero section of a degree-zero line bundle, hence nowhere vanishing. Nakayama gives a trivialization over the thickening. Conversely a principal divisor gives such a section. To test primitivity, [unit-pivot elimination](local_matrix.py) removes one row and column per unit pivot. If every entry is even, divide the matrix and the modulus by two. These steps preserve existence of a solution with at least one odd coordinate.

## Thirteen: a rank-one cyclic quotient

Here $Y_{13}$ has three rational residues, $(1,0,1), C,W$. First exclude the disk of $(1,0,1)$ using the smooth cyclic quotient $H:v^{13}=t(1-t)^2$ with unique point $I$ above infinity and $T_0$ above zero. The map from $F_{13}$ on $Z\ne0$ is $x=-X/Z,\ y=-Y/Z,\ t=x^{13},\ v=xy^2$. The cyclic cover has good reduction at two, as the tame branch sections $0,1,\infty$ are distinct. The Jacobian has rational rank at most one by Shu, and its rational torsion has odd order by Gross and Rohrlich. Interchanging the exponents $1,2$ identifies the model with Shu's $r=2$. See the [rank calculation](../thirteen/sextic-orbits.md), [Shu, Corollary 4.18](https://arxiv.org/pdf/1809.09285) and [Gross–Rohrlich, Theorem 1.1](https://doi.org/10.1007/BF01403161).

Let $T=[T_0-I]$, so $13T=0$ by the divisor of $t$. Let $G=[Q+\bar Q-2I]$ with $(t(Q),v(Q))=(-\omega,-\omega^2)$ for a primitive cube root $\omega$. For a putative rational point in the affine disk let $D$ be the degree-six permutation fiber pushed to $H$, minus $6I$. Both are rational classes. On $s=1$ the cubic is $z^3-z^2+bz-c$. Its only lifts of the coefficient pair modulo four satisfying $N_{13}=0$ are $(0,1),(0,3)$. In both cases it splits with distinct roots over the unramified cubic ring modulo four, and permuting the roots computes $D$ there.

The [modulo-four certificate](thirteen.py) tests each $0\le k<13$. The table gives the unique cusp shift making each class zero modulo two, and its behavior modulo four for that shift.

| Rational class | $k$ in the shift $+kT$ | Shifted class modulo four |
|---|---:|---|
| $5G$ | 7 | nonzero |
| $5D$ at either lift | 12 | nonzero |
| $5(D+G)$ at either lift | 6 | nonzero |

The rational elements of $K_1/K_2$ coming from $K_1\cap J_H(\mathbb Q)$ span at most one binary dimension by the rank and odd torsion. The first two shifted classes have nonzero images there. Their sum has the third nonzero image, since $7+12\equiv6\pmod{13}$. This excludes both lifts.

The basis used for functions with poles at most $M I$ consists of
$$
t^i v^j/(1-t)^{\lfloor 2j/13\rfloor},\quad i\ge0,\quad 0\le j<13,\quad
13i+3j-13\lfloor 2j/13\rfloor\le M.
$$
The pole orders at $I$ are distinct. Completeness follows by separating powers of $v$ over the unramified extension containing $\mu_{13}$. A coefficient on each eigenspace is rational in $t$, regular away from $1,\infty$, and its pole at $1$ is bounded by $\lfloor 2j/13\rfloor$. At $T_0$ the orders are the distinct integers $13i+j$. These facts also hold on the special fiber and give an integral basis by successive lifting of coefficients (or the same eigenspace computation over the base). To impose the other multiplicities, expand in the étale coordinate $t-t(Q')$ at each torus place $Q'$. The two residue fields needed have degrees two and three. The certificate uses the monic defining polynomials $z^2+z+1$ and $z^3+z^2+1$ for their unramified rings and imposes the vanishing of every coefficient in the power basis. Primitivity is tested as at eleven.

The remaining two disks contain $C$ and $W,L$, respectively. The interpolation test below gives at most one and two points in these disks **given that $W,L$ are both present**. Thus $Y_{13}(\mathbb Q)=\{C,W,L\}$. The [orbit theorem](../thirteen/sextic-orbits.md) translates this exact quotient calculation into the sextic claim.

## Independent differences in a residue disk

Let $V$ be a space of differentials on a curve over $\mathbb Q_2$ pulled back by a curve-to-abelian-variety map whose target has rational rank $r$. Translations and divisor correspondences may be used. At each of several distinct rational residue disks suppose there are $m+1$ distinct rational points with coarse coordinates $t_0,\ldots,t_m\in 2\mathbb Z_2$. Disks with $m=0$ impose no conditions. Define $L(m)$ as the largest of $m$ and all $n>m$ for which some $1\le i\le m$ satisfies
$$
 n-i+v_2(i)\le v_2(n).
$$
Only $2^{n-m}\le n$ need be tested. If the integral differentials in $V$ map onto the first $L(m)$ Taylor coefficients simultaneously in every selected disk, the sum of the $m$'s is at most $r$.

Indeed, restrict a primitive $\sum_{n\ge1} a_{n-1} t^n/n$ to the $m+1$ points and interpolate a polynomial of degree at most $m$. Its nonconstant coefficients are linear combinations over $\mathbb Q_2$ of the differences of values. The coefficient of $t^i$ in the remainder of $t^n$ modulo $\prod(t-t_j)$ belongs to $2^{n-i}\mathbb Z_2$ for $n>m$, by weighted homogeneity in the roots or by scaling $t=2z$. Multiply row $i$ by $i$. Choose integral forms with any prescribed unit vector among the first $m$ coefficients and zeros in every other jet through $L(m)$, simultaneously in all disks. Surjectivity modulo two lifts to exact surjectivity of the finite jets over $\mathbb Z_2$. Every term after $L(m)$ contributes an even integer to every row, and the tail converges. The resulting matrix is the identity modulo two. Hence the logarithms of the images of the within-disk differences span dimension at least $\sum m$, proving the claim. For one or two differences, $L(1)=L(2)=2$.

Use the block for $(1,2,p-3)$ of the [Schur differential calculation](../twentynine/block-counts.md). Its characteristic-zero forms on $Y_p$ are the weight-$(p-6)$ Schur numerators times the common weighted residue differential. Their use for integral jets at two merits care. On the free charts the residue is regular after dividing by a unit partial derivative. At the chart with fixed coordinate of weight $e=2,3$, let $z$ be the remaining free cover variable after implicit substitution. The weighted volume form contributes the factor $e$, and the residue is, up to sign,
$$
  e\,S(z)\, dz/N_{\rm dep}(z).
$$
The denominator is a unit. Every term of $S(z)/N_{\rm dep}(z)$ has index $e-1\pmod e$ by invariance of the differential in characteristic zero over $\mathbb Z_2$. The denominator itself is invariant because its weight modulo $e$ is zero when its constant term is a unit. Replacing $e z^{e-1}dz$ by $d(z^e)$ gives integral coefficients in the coarse parameter without dividing a residue-field coefficient by two. Numerators and full differentials therefore give the same ranks for any complete prefix of jets, by triangular multiplication by a common unit on each disk. The chart with $b=c=u$ likewise contributes a unit $u$. The forms used here lie in the pullback space over $\mathbb Q_2$, so one may take any integral linear combination of these expressions.

At thirteen the known pair $W,L$ already gives one within-disk difference. A third point in their disk would require two independent differences. A second point in the cusp disk would require one difference in each disk. The [jet calculation](secants.py) gives rank two for the first two coefficients at $W$, and rank four for the first two at both $C,W$. Each case contradicts rational rank one.

At 29 take the same cyclic quotient. Shu gives $\operatorname{rank}_{\mathbb Z[\zeta]}J_H(\mathbb Q(\zeta)) + \dim\Sha[1-\zeta]=6$. The prime 29 is regular and congruent to one modulo four. The triple $(1,2,-3)$ is wild split: for $q(a)=(a^{28}-1)/29\bmod29$, the value $12q(4/27)$ is a nonzero square. Regularity gives the Bernoulli condition in McCallum's theorem at indices 14 and 16. Thus $\dim\Sha[1-\zeta]\ge2$ and the rational rank is at most four, by semilinear Galois descent on the cyclotomic vector space. This is algebraic and uses no finiteness assumption on $\Sha$. [McCallum–Tzermias, Theorem 1.1](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf) · [Shu, Corollary 4.18](https://arxiv.org/pdf/1809.09285)

There are three residue disks. Eight rational points would give five within-disk differences by choosing points from the occupied disks. In all 21 distributions of five differences the indicated two-adic prefix jets have full row rank in this one block. Thus at most seven rational points occur, including the two known ones.

## The next rank calculation at 29

The argument at thirteen suggests a specific target. For the cyclic factor with weights $(1,3,25)$ at 29, Shu gives rank at most five. Gross–Rohrlich give an explicit rational point of infinite order on this factor from the standard quadratic Fermat pair. Proving that the rank is exactly one would supply its full rational logarithm direction without computing the index of that point in the global Mordell–Weil group. Its reduction at two and a comparison with the three quotient disks could then be tested by the same finite-ring method. A rank-one proof alone would still leave those local tests to perform. Gross–Rohrlich's infinite-order theorem applies to all four distinct-weight factors here, so none supplies a rank-zero shortcut. [Gross–Rohrlich, Theorem 2.1](https://doi.org/10.1007/BF01403161) · [Existing rank bounds and factors](../twentynine/block-counts.md)

## Reproduction and verification status

Run from this directory using Python with NumPy and python-flint. All finite checks are deterministic. The geometric identifications, published inputs and passage from the finite rings to rational points are manuscript arguments awaiting independent review. Lean checks the two cubic trace identities and discriminant values, the denominator inequality used for $m\le2$ and the two possible digits of a cyclic group in an exponent-two target. The full theorems have not been formalized.

```sh
python eleven.py
python thirteen.py
python secants.py
```

Run [Interpolation.lean](Interpolation.lean) in the repository's [pinned Lean environment](../thirteen/lean).
