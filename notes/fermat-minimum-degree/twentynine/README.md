# Exponent 29

The [exponent-prime logarithm argument](../exponent-logarithms/) gives a new proof draft of $D(29)=24$ without the odd class-number hypothesis. It excludes every non-torsion point through degree 23. The earlier independent reductions and conditional tests below document the other approaches to this minimum.

The [good-prime depth calculation](../sextic-points/good-prime-depth.md) locates all four standard rational classes at depth four. At 173 a rational quotient point must reduce to a cusp or the cube-root point. A mixed quadratic point must split at 1741 and be unramified at 173.

One [quintic intersection is a single point of degree 145](quintic-local-fields.md). The exact field discriminant exponent at seven is 89. Two congruences on the quintic coefficients exclude the entire range of point degrees through 27 in that family. A third congruence forces irreducibility.

The [simultaneous plane-equation calculation](plane-equations.md) gives exact least plane degrees in 21 degree-16 and 45 degree-18 binary disks, and determines all three-prime reductions compatible with a degree-16 cubic or degree-18 conic.

Under the odd class-number hypothesis, [a degree-19 point would exclude degree six and allow at most one degree-twelve point](degree-nineteen-compatibility.md). The [cyclotomic character test](../cyclotomic-reduction/cusp-character.md) links reductions at 2, 29 and 59 in degrees sixteen and eighteen.

A sharper target for the remaining degrees is available without a rank assumption. **If $16\le D(29)\le23$, a point attaining it lies on no rational line.** More generally a minimum in $(p/2,p-2]$ lying on any rational line must lie on $X+Y=Z$. Indeed its complementary intersection divisor has degree at least two and strictly less than the minimum. The only torsion or cusp points of degree below $p-1$ are the three rational cusps and the standard conjugate pair. All five are on $X+Y=Z$. A different rational line can contain at most one rational cusp and cannot contain the conjugate pair. Its intersection at that cusp is simple unless it is the cusp tangent, which uses the entire degree $p$ there. This contradicts the complementary degree. At 29 the distinguished line's sole non-torsion point has degree 24, by rational irreducibility of its residual polynomial. Equivalently, finding a point of degree $16$ through $23$ on a different rational line would itself force a non-torsion point of degree at most $29-d$ somewhere on that line. The [local classification at 29](../line-irreducibility/line-ramification.md#the-exponent-prime-in-the-ordinary-and-distinguished-reductions) and the [calculation of the 30 other closed torsion translates](../line-irreducibility/bitangent-degrees.md#how-many-translates-of-a-point-on-the-distinguished-line) give separate restrictions.

For such a hypothetical minimum the least degree $e$ of a rational auxiliary equation is between two and five when $16\le d\le20$, and between two and six when $21\le d\le23$. Indeed the $\binom{e+2}{2}$ affine monomials of total degree at most $e$ take values in a $d$-dimensional rational vector space. A least-degree equation is rationally irreducible, and its Newton polygon must be two-dimensional by the [all-prime gap for collinear support](../conic-exclusion/torus-contacts.md#a-degree-gap-for-every-curve-with-collinear-support). Thus the remaining simple intersections are a specific target even if one assumes the lower bound 16.

An [unconditional conic obstruction](../conic-exclusion/conic-degree-gap.md) excludes degrees 11 through 26 on every plane conic with smooth reduction at 29. A degree-six point on such a conic would require the unique reduction $(X+Y+Z)^2=6(XY+YZ+ZX)$. The result also treats pairs of reduced lines whose node is off the distinguished line and which avoid the cusp tangents and the distinguished line as components.

The [integral modular fiber theorem](integral-modular-fibers.md) excludes integral modular invariants from every noncentral rational or imaginary quadratic quotient point at 29. The reduced denominator of $j$ at a noncentral rational point would exceed $10^{4200}$. For a [real quadratic point with integral $j$](integral-modular-fibers.md#real-quadratic-integral-fibers-at-29), the trace of the unit $(X+Y)(Y+Z)(Z+X)/(XYZ)$ would have absolute value greater than $10^{1376}$.

A [primitive power decomposition](sextic-power-descent.md) factors the common denominator of a rational point on the permutation quotient into two coprime parts. At exponent 29 the existing local restrictions force the denominator in the cube-root disk to exceed $10^{388}$. The existence of a nonstandard rational point there remains open.

Working on the [Fermat disks themselves](../conic-exclusion/standard-contact.md) also treats singular conic reductions. Under the descent assumption below, a degree-12 point would lie on a unique cubic with one of three explicit reductions, and the least plane-equation degree for a degree-19 point is five.

Assume the class number of $L=\mathbb Q(2^{1/29})$ is odd. Stoll's computation gives class number one under GRH. The argument below uses no uniform $abc$ inequality. It is a computer-assisted proof draft, pending independent review.

**Every rational effective divisor of degree at most fifteen on the exponent-29 Fermat curve is a sum of rational cusps, copies of the quadratic torsion orbit and the pullback of a rational effective divisor of degree at most two on the permutation quotient.** Together with the [exclusion of degree seventeen](closed-disks.md), this gives
$$
D(29)\in\{6,12,16,18,19,20,21,22,23,24\}.
$$
There are no closed points of degrees seven through eleven or thirteen through fifteen. A non-torsion point of degree six would have an $S_3$-Galois residue field, and its six conjugates would be exactly the six orderings of its homogeneous coordinates. [Stoll, §7 and Corollary 7.7](https://arxiv.org/abs/1506.04286)

The [higher symmetric-power argument](higher-divisors.md) gives the proof beyond degree eleven, the exponent-31 classification through degree thirteen and the exponent-37 classification through degree fifteen. The [virtual-unit computation](expanded-primes.md) covers exponents up to 59.

For degree 16 the [coordinate-swap reduction](closed-disks.md) gives an octic power equation. A [descent at 29 and 59](octic-descent.md) rules out all candidate octics of primitive coefficient height up to $3^{29}$.

The [rank obstruction](../sextic-points/rank29.md) gives at most five rational quotient points, hence at most three sextic closed points under the class-number assumption above. The [two 29-adic disks](exponent-disks.md) describe all rational and quadratic local quotient points. The [cyclotomic divisibility test](cyclotomic-depth.md) restricts the depths of rational divisor classes independently of these rank bounds.

Here is an exact smaller problem for degree six. Compute $N_0=3$, $N_1=1$, $N_2=1-2B$ and $N_j=N_{j-1}-BN_{j-2}+CN_{j-3}$. Then $D(29)=6$ if and only if $N_{29}(B,C)=0$ has a rational solution for which $T^3-T^2+BT-C$ is irreducible with nonsquare discriminant. For the forward direction the distinguished line supplies an irreducible orbit of degree 24, as checked below. Off that line normalize the sum of the coordinates to one. Their unordered triple is Galois invariant, so the second and third elementary symmetric functions $B,C$ are rational. A transposition fixing a projective torus point either gives two equal coordinates, which would require a 29th root of $-2$, or fixes a zero coordinate. The fixed torus points of a 3-cycle are torsion. Thus a non-torsion sextic orbit is free under $S_3$. Permutations preserve its field and define six distinct automorphisms of it. Conversely the three cubic roots give the required point in the splitting field. The sum-one normalization recovers the roots from the coordinate ratios. The point is non-torsion since a torsion solution in degree six has affine coordinates among the sixth roots of unity. Equivalently its three homogeneous coordinates then sum to zero or a coordinate ratio has order divisible by 29.

## A single possible direction on the hyperelliptic quotient

Write $p=29$, $g=14$, $\lambda^p=2$, and $H:w^2=1+4t^p$ with Jacobian $J$. For the Fermat equation $X^p+Y^p+Z^p=0$ use
$$
t=-XY/Z^2,\qquad w=1+2(X/Z)^p
$$
and the corresponding maps with the other two choices of denominator. Swapping the numerator coordinates acts by the hyperelliptic involution on $H$.

Stoll's proof of Proposition 7.4 embeds the global 2-Selmer group into the local squareclasses in $L_2=\mathbb Q_2(\lambda)$. Here $29^2\nmid2^{28}-1$. The global representatives are units times a possible power of $\lambda$, modulo squares. The Kummer norm is a square, excluding an odd power of $\lambda$ and ensuring positivity at the unique real embedding. The odd class number supplies the global ideal and injectivity assertions. Good reduction follows from the model $s^2+s=t^p$, $w=1+2s$. Both $J(\mathbb F_2)$ and the torsion subgroup of $J(\mathbb Q_2)$ have odd order. [Stoll, §7](https://arxiv.org/abs/1506.04286)

The fourteen entries in [positive_units.json](positive_units.json) are polynomials in $\lambda$, in ascending coefficient order. Their resultants with $X^{29}-2$ are one. Their local squareclasses are independent, so Dirichlet's unit theorem makes them a basis of the positive global units modulo squares. To compute local coordinates on units, proceed through the filtration $1+\lambda^i\mathcal O_{L_2}$, $1\le i\le 2p$. At an odd $i$ or at $i=2p$ remove the leading digit by multiplying by $1+\lambda^i$ and record that bit. At an even $i<2p$ multiply by $(1+\lambda^{i/2})^2$, recording nothing. All units congruent to one modulo $\lambda^{2p+1}$ are squares by Hensel's lemma. This computes the coordinates in Stoll's local squareclass basis. Arithmetic modulo 8 suffices.

For $1\le j\le g$ take the local divisor $D_j$ consisting of the points with $t^j=2$ on the branch at $(t,w)=(0,1)$, less $j$ times that base point. Its Kummer image is $1-2(-1)^j\lambda^{2j}$, by multiplying the factors $1+\lambda^2 t$ over these roots. Its sole recorded bit is $p+2j$. The resulting independent classes span $J(\mathbb Q_2)/2J(\mathbb Q_2)$ by its dimension $g$. The global unit space and this local image have joint dimension 27. Their unique common nonzero vector is the sum for $j=2,3,4,5,6,7,8,12$.

Use logarithm coordinates for the forms $t^{i-1}dt/w$, $1\le i\le g$. The digit of $\log(D_j)/2$ is $e_j+e_{2j}$, omitting the second term for $2j>g$. Indeed expand $1/w=\sum_{a\ge0}(-1)^a\binom{2a}{a}t^{pa}$. The trace of the integrated monomial at $t^j=2$, divided by two, vanishes unless $i+pa=jh$, when its factor is $2^{h-1}/h$. This contributes modulo two only for $h=1,2$ and $a=0$. The resulting triangular change of basis is invertible. The classes $D_j$ generate the pro-2 part over $\mathbb Z_2$ by the preceding basis test. Thus $\log/2$ identifies it with $\mathbb Z_2^g$. In these coordinates the unique possible primitive global direction has binary value $W=8790$, with $e_1$ as the low bit. Injectivity of global Kummer classes into the local group means that, if the rational rank is one, a generator modulo torsion has primitive local logarithm after this normalization. If the rank is zero its logarithm space vanishes. In either case the first nonzero normalized digit of a rational logarithm lies in the indicated line. The proof uses this upper bound throughout.

## Divisors over the residue field

For $1\le n\le17$ raising to the 29th power on $\mathbb F_{2^n}$ is bijective, since the order of two modulo 29 is 28. The power map identifies the geometric points over each of these fields, compatibly with Frobenius, with those of the projective line. Thus the number of rational effective divisors of degree $d\le17$ on the reduction is $2^{d+1}-1$. The degree-one places are the three rational cusps and the degree-two place is the reduction of the pair $(\omega:\omega^2:1)$, $\omega^2+\omega+1=0$. These four places have rational reference divisors whose projected logarithms vanish. The cusp classes project to odd torsion and the torsion pair projects to a hyperelliptic fiber.

At each other residue place $(\bar x,\bar y,1)$ of degree $n$, take a reference lift to the unramified degree-$n$ extension by lifting $x$ in the polynomial basis and taking the unique unit 29th root for $y$. The Kummer image of the reference divisor minus $n$ times the point at infinity on $H$ is $\operatorname{Norm}(1+\lambda^2 t)$ modulo squares. If $M$ is the multiplication matrix of $t$ on the unramified ring, this norm equals $\det(1+\lambda^2 M)$. Its reduction modulo 8 determines its squareclass, which the above basis converts to a digit of $\log/2$. The three maps supply three blocks. The verifier repeats the norm calculation after independently changing every first digit of $x$ at the places of degrees three through five, and checks the predicted displacement.

For clarity, the tangent test uses the full local symmetric power, including divisors with ramified support. In a residue cluster of multiplicity $m$ take $u$ centered at the reference lift. Two divisors congruent through depth $s$, in the sense that their monic cluster polynomials have coefficient differences $2^s z_j$, differ at the next digit by the variables $\bar z_j$ in the residue field. The digit of the integral of $f(u)du$ on their difference after division by $2^s$ is
$$
\operatorname{Tr}\left(\sum_{j=1}^m [u^{j-1}]f\,\bar z_j
+\mathbf1_{s=1}\sum_{j=1}^m [u^{2j-1}]f\,\bar z_j^2\right).
$$
Use the signed coefficients of the reciprocal cluster polynomials, both congruent to 1 modulo two. Apply $-2^{-s}\log$ to their ratio. Replacing the denominator by 1 preserves the first digit in the linear term, and the only surviving nonlinear term is the shallow square. Pair coefficients against $f$ and trace to $\mathbb F_2$. This proof applies to two varying divisors as well as to a fixed reference.

In the chart with one unit coordinate normalized to one, denote the free and dependent indices by $a,b$. The reduced pullback differential is $x_a^{v_a-1}x_b^{v_b-p}du$, where $v_i=i'$ on the two numerator coordinates and $v_k=p-2i'$ on the denominator, for $1\le i'\le g$. This follows by differentiating $-XY/Z^2$ and using the Fermat equation. Signs disappear in the residue field. These expansions give a binary column for each elementary coefficient digit. Append one copy of $W$ in each of the three output blocks to allow all possible rational logarithms.

If the reference offset is outside the shallow column span, the whole disk is excluded. In a standard disk, independence of the columns at both depths isolates the reference by taking the first nonzero digit. When every nonstandard multiplicity is even, the first offset vanishes. If the shallow columns are independent modulo the three lines, a putative divisor is congruent to the reference modulo four. The reference digit after division by four is then the sum of its first reference digits weighted by half the multiplicities. If this is outside the deep span, the disk is excluded.

## Why a one-dimensional kernel gives a full permutation orbit

Three degree-six residue divisors have one-dimensional kernel at each of the two depths. They are the full $S_3$-orbits counted with stabilizer multiplicities. One consists of the three cusps twice each, one of the two torsion residues three times each, and one of the six torus points of degree three. At the latter points, the coordinates satisfy the line equation over $\mathbb F_8$, and the six orderings give distinct projective points. Write $s_1,s_2,s_3$ for the elementary symmetric forms in the three coordinates. The following degree-zero rational functions are integral on their respective disks.

| Underlying orbit | Invariant function | Reduction order at each geometric point |
|---|---|---:|
| Three cusps | $s_1^2/s_2$ | 2 |
| Two torsion residues | $s_1^3/s_3$ | 3 |
| Six cubic residues | $s_2^3/s_3^2-1$ | 1 |

In the chart $(x,y,1)$ the Fermat equation gives $y'=(x/y)^{28}$ modulo two. At a cusp with $x=0$, $s_1'=1$ and $s_2$ is a unit. At the torsion residue $s_1'\ne0$ and $s_3$ is a unit. At the cubic residues $y'=1$, $s_2'=x+y=1$ and $s_2s_3\ne0$. The ratio $s_2^3/s_3^2$ there is fixed by Frobenius, since it is invariant on that full orbit, so its nonzero residue is one. These facts give the displayed orders.

For any $z\in2\mathbb Z_2$ take the local fiber of the indicated function above $z$ in all the disks of the orbit. It is a rational 2-adic effective divisor $E_z$ of degree six, stable under every permutation. To see the degree and dependence on $z$, over each unramified residue ring $R$ apply Weierstrass preparation to $h(u)-z$ over $R[[z]]$ for its $(2,z)$-adic topology. The distinguished factor has degree equal to the displayed order. Its constant coefficient is $(h(0)-z)/U(0,z)$ with $U(0,z)$ a unit and $h(0)\equiv0\bmod 2$. Its derivative in $z$ is a unit modulo $(2,z)$. Thus $E_z$ and $E_{z+2^s}$ have equal cluster coefficients modulo $2^s$ and differ modulo $2^{s+1}$ for every $s\ge1$. Adding a fixed divisor on the standard support preserves this property, since multiplication by a monic cluster polynomial remains injective on coefficient displacements modulo two.

The three projected logarithms of $E_z$ vanish. For each map the transposition fixing its denominator induces the hyperelliptic involution, so it negates the projected class based at infinity, while fixing the divisor. The same vanishing holds for the standard padding. Suppose the verifier finds a one-dimensional kernel at both depths in a disk containing such a padded family. For a rational divisor $D$ in the disk, start with $D\equiv E_0+\mathrm{padding}\bmod2$. At level $s$, either the next digit already agrees or the difference is the unique nonzero kernel digit, since the family member has zero projected logarithms and $D$ has rational ones. Replacing $z$ by $z+2^s$ realizes exactly that other digit. Iteration gives $z\in2\mathbb Z_2$ and equality of divisors. Subtracting the fixed rational padding from $D$ shows that its sextic remainder is globally rational, and geometric $S_3$-invariance descends from the local equality. A free orbit of six points is a quotient fiber. At a point with stabilizer, the same conclusion follows because a finite group quotient of a smooth curve in characteristic zero has fiber multiplicities equal to the stabilizer orders. In this family the entire orbit divisor with those multiplicities is obtained from the local fibers: near each special point the only possible repetitions arise from stabilizers or a ramified value. More explicitly, on a generic nearby fiber each disk contains one orbit under its stabilizer (the invariant map on a disk has degree equal to that stabilizer order); specialization gives the same orbit-multiplicity statement at all values.

The [cuspidal descent](cuspidal-descent.md) connects the disk at 29 to reductions at other primes. Every noncentral rational quotient point has primitive height greater than $10^{662}$. The same descent gives a split-prime denominator restriction at every regular exponent for points in the cusp disk.

## A local restriction on the remaining sextic equation

At 29 the coordinates of a hypothetical sextic can reduce only to a cusp or a primitive cube-root point. In fact, for any place of ramification index $e<p$ and primitive homogeneous coordinates, $S=X+Y+Z$ reduces to zero. Substituting $Z=S-X-Y$ into the Fermat equation gives
$$
\big((X+Y)^p-X^p-Y^p\big)/p\equiv0
$$
in the residue field. Every mixed term involving $S$ vanishes after division by $p$, and $S^p/p$ vanishes since $p>e$. In the chart $Y=1$ the remaining nontrivial factor at $p=29$ has three irreducible factors of degree eight modulo 29, outside a sextic residue field. The point at infinity in that chart is a cusp.

Write $v(29)=1$. In the cusp case permute to $(u,y,1)$ with $v(u)=k>0$ and $y\equiv-1$. If $a=v(y+1)$ then $a\ge1/e$, so $(p-1)a>1$. The binomial expansion of $y^p+1$ gives $1+a=pk$. Consequently $v(s_1)=k$ and $v(s_2)=0$. With $B=s_2/s_1^2$ and $C=s_3/s_1^3$, the projective identity $s_1s_2-s_3=(X+Y)(Y+Z)(Z+X)$ gives the exact conditions
$$
v(B)=v(C)=-n<0,\qquad v(B-C)=13n-1,
$$
where $n=2k$ is an integer because $B$ is rational. In particular $B-C\in29^{12}\mathbb Z_{29}$.

In the other case the point reduces to $(\omega,\omega^2,1)$ up to permutation. The simple roots of $T^2+T+1$ lift to the local field. Write $x=\omega+\delta$, $y=\omega^2+\epsilon$. Divide the Fermat expansion by $p$. All terms beyond the linear ones have valuation at least twice $\min(v(\delta),v(\epsilon))$, since $e\le6<p-2$. The two linear terms must cancel to first order, giving $v(\delta)=v(\epsilon)=k>0$ and $\epsilon=-\omega^2\delta+O(\delta^2)$. Thus $v(s_1)=k$, $v(s_2)\ge2k$, and $s_3$ is a unit. It follows that $B\in\mathbb Z_{29}$ and $v(C)=-m<0$. The two highest coefficients of $N_{29}/29$ as a polynomial in $C$ are $5-B$ and $45B^2-165B+99$. All the lower coefficients are integral at 29 except for $1/29$ in the constant term. First divide the equation by $C^9$ to obtain $B\equiv5\bmod29$. Then divide by $C^8$ and use $45\cdot5^2-165\cdot5+99=399$. This gives
$$
v(B-5)=m,\qquad (B-5)C\equiv22\pmod{29}.
$$
These are necessary conditions for rational solutions of the specified cubic type; they leave both local branches open.

## A sufficient criterion across prime exponents for quadratic points

Let $p\ge11$ be a prime with $p\equiv5\bmod6$, set $g=(p-1)/2$ and $k=\lfloor\log_2 p\rfloor$. Suppose that $k$ is even and the binary expansion of $g$ has an odd number of ones. If $p^2\nmid 2^{p-1}-1$ and $\mathbb Q(2^{1/p})$ has odd class number, every rational effective divisor of degree two on $F_p$ is supported on the three rational cusps or the quadratic torsion pair. This criterion does not need a table of fundamental units or a rank-one bound. The class-number hypothesis is individual to each exponent.

Use the same quotient and the basis $D_j$ above, now for $1\le j\le g$. In its Kummer basis consider the two binary linear forms whose combined value on $D_j$ is
$$
s_j=(1,\mathbf1_{3\mid p-2j}).
$$
They vanish on global unit classes by Hilbert reciprocity. Indeed the local Hilbert symbols with $\lambda-1$ and $1+\lambda^3$ have exactly these values on $1+\lambda^{p+2j}$, by taking $m=p-2j$ in Stoll's Lemma 7.5. Both testing classes are represented by positive global units. The local image of every global Kummer class is represented by a global unit under the arithmetic hypotheses above. In the logarithm basis the column at index $i$ of these two forms is
$$
\ell_i=\sum_{a\ge0,\ 2^a i\le g}s_{2^a i},
$$
since $D_j$ has log digit $e_j+e_{2j}$. The forms kill the first nonzero digit of every rational logarithm: the injection of the global quotient modulo two into the local quotient permits dividing a locally even rational class by two globally and iterating. The local log divided by two is a lattice isomorphism on the pro-2 part by the triangular basis above. Odd torsion contributes zero. [Stoll, Proposition 7.4 and Lemma 7.5](https://arxiv.org/pdf/1506.04286)

There are seven degree-two disks over $\mathbb F_2$. Consider the six supported on cusps. At a cusp use the vanishing coordinate as local variable $u$. The remaining variable is $1+O(u^p)$ in the reduction. For a cluster coefficient of weight $j=1,2$, in each of the two quotient maps whose denominator stays nonzero the column is $\ell_j$ at depth $s\ge2$ and $s_j=\ell_j+\ell_{2j}$ at depth one. In the map whose denominator vanishes the column is $\ell_g$ for $j=1$ and zero for $j=2$ at both depths. These formulas follow from the exponents $i-1$ and $p-2i-1$ of the free coordinate in the reduced differential. We have $\ell_g=(1,0)$, $s_1=(1,1)$, and $s_2$ has first bit one. The first bits of $\ell_1$ and $\ell_2$ are respectively $k$ and $k-1$ modulo two. For a double cusp the denominator distinguishes the weight-one column and the weight-two column is nonzero. For two distinct cusps the two nonzero columns differ at either vanishing denominator, since $\ell_g$ differs from $\ell_1$ and from $s_1$. This proves independence in all six disks.

At the remaining residue pair $(\omega,\omega^2,1)$ take $u=x-\omega$ and use $y'=\omega^2$ modulo two. For the three maps, the constant coefficients $a$ of the pullbacks of $t^{i-1}dt/w$ run over $1,\omega,\omega^2$, independently of $i$. Direct differentiation of the monomial in the tangent test gives linear coefficient $\mathbf1_{2\mid i}a^2$. Thus for displacement $v\in\mathbb F_4$ the deep column is $\operatorname{Tr}(av)\sum_{i=1}^g\ell_i$ in each map. Its scalar vector is nonzero: its first bit is $\sum_{j=1}^g(1+v_2(j))=2g-\operatorname{popcount}(g)$ modulo two. At depth one the square term cancels exactly the even indices, using $\operatorname{Tr}((av)^2)=\operatorname{Tr}(av)$. The shallow scalar vector is $\sum_{i\ {\rm odd}}\ell_i=\sum_{j=1}^g s_j$. For $p=6h+5$ this is $(h,h+1)$ modulo two, since $g=3h+2$ and $3\mid p-2j$ occurs for $j\equiv1\bmod3$. Hence it too is nonzero. The three traces detect every $v\ne0$ by the nondegenerate trace pairing. In every disk the first differing digit from its rational standard reference is therefore impossible.

## Replaying the finite calculations

With Python, NumPy and python-flint installed, run the [certificate](selmer_sieve.py) from this directory.

```sh
python selmer_sieve.py
python selmer_sieve.py --prime 31
```

| Degree | Isolated reference | Excluded at first digit | Excluded at second digit | Permutation fiber with padding |
|---:|---:|---:|---:|---:|
| 2 | 7 | 0 | 0 | 0 |
| 3 | 13 | 2 | 0 | 0 |
| 4 | 22 | 9 | 0 | 0 |
| 5 | 34 | 29 | 0 | 0 |
| 6 | 48 | 74 | 2 | 3 |
| 7 | 64 | 176 | 6 | 9 |
| 8 | 81 | 392 | 17 | 21 |
| 9 | 99 | 850 | 35 | 39 |
| 10 | 117 | 1793 | 71 | 66 |
| 11 | 135 | 3733 | 125 | 102 |

For the upper bound take a root of $((1+T)^{29}-T^{29}-1)/(29T(1+T)(1+T+T^2))$. All its factors have degree three modulo 3 and degree eight modulo 7, so every rational factor has degree divisible by 24. Its degree is 24. The associated point $(T:1:-1-T)$ is non-torsion since the standard quadratic roots and the cusps were removed. An independent reduction modulo 29 supplies the degree-eight assertion in the sextic local test above.

**Exponent 31.** Stoll's class-number computation for $\mathbb Q(2^{1/31})$ likewise gives one under GRH, and $31^2\nmid2^{30}-1$. The fifteen [explicit positive units](positive_units_31.json) span a 15-dimensional local space. Its intersection with the local Kummer image has dimension one, giving primitive log digit 30766. The certificate includes the primitive cusp residues in degree five and the additional torus residues in degree ten. Every rational effective divisor through degree thirteen is standard plus a full permutation pullback. The degree-24 residual polynomial of the distinguished line has only degree-eight factors modulo 3 and degree-twelve factors modulo 23. Hence $D(31)\in\{6,12\}\cup[14,24]$ under the stated class-number condition. [Higher-degree proof](higher-divisors.md)

The orbit statement for degree six at exponent 29 gives an affirmative case of Tzermias's Question 1.1 under the indicated hypothesis. His published exponent-eleven theorem and parametrization were obtained by different quotient calculations. The finite computations here use exact arithmetic. The descent and symmetric-power arguments are manuscript proofs. [Tzermias, Question 1.1 and Theorem 1.2](https://www.impan.pl/shop/en/publication/transaction/download/product/83103)
