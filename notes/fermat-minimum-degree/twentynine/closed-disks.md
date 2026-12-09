# Degree 17 and the field of a degree-16 point at exponent 29

Assume that $\mathbb Q(2^{1/29})$ has odd class number. On the Fermat curve $F_{29}$ there is no closed point of degree 17. In particular, over every number field of degree 17 the only points are the three rational cusps, using Fermat's Last Theorem over $\mathbb Q$. A degree-16 closed point, if one exists, has a residue field quadratic over an octic field. Exactly one transposition of the three coordinates preserves its Galois orbit, and its image on $F_{29}/S_3$ has degree eight. These are computer-assisted deductions. Stoll verified the class-number hypothesis under GRH. [Stoll, Proposition 7.4 and Corollary 7.7](https://arxiv.org/pdf/1506.04286)

## Combining three first digits

For each denominator use the map to $H:w^2=1+4t^{29}$, for example $t=-XY/Z^2$, $w=1+2(X/Z)^{29}$. In all three maps subtract the degree times the point at infinity on $H$. Under the stated assumption the [descent calculation](README.md) shows that every rational logarithm, normalized by division by two, lies in a common $\mathbb Z_2$-line with possible primitive residue $W=8790$ in the fourteen differential coordinates. Rank zero is covered by the same test.

Suppose an effective rational divisor on $F_{29}$ has a prescribed reduction at two. Let $a$ be the three-block log digit of the chosen references and $B$ the three-block shallow column matrix. Its three projected first digits necessarily satisfy
$$
(b_0W,b_1W,b_2W)=a+Bv,\qquad b_k\in\mathbb F_2.
$$
The same vector $v$ of symmetric-power parameters occurs in all three projections. This condition can force one projected digit to vanish even when each projection admits a nonzero first digit in isolation.

Here is the lifting step for a chosen projection. Suppose its reduced divisor on $H$ consists of $m$ full hyperelliptic fibers counted with residue degrees, and padding at the cusp references $(0,0),(0,-1),\infty$ in the model $s^2+s=t^{29}$. Use the family of sums of fibers and those fixed cusp lifts. Its projected logarithm vanishes because the fibers are equivalent to twice infinity and the cusp classes are torsion. Its $m$ parameter digits inject into the kernel at every level by [the local argument for full fibers](higher-divisors.md#fitting-several-quotient-fibers-in-a-residue-disk).

If the chosen first digit vanishes and the shallow matrix on $H$ has kernel dimension $m$ before adjoining $W$, a member of the family agrees with the entire projected divisor modulo four. At every subsequent level suppose the deep matrix has kernel dimension $m$ and $W$ lies outside its image. The log digit of the difference from the matching family member is simultaneously in the deep image and in the span of $W$, hence zero. The family digits again fill the kernel. Lifting its parameters successively and taking their limit identifies the projected divisor itself with a family member. If $W$ lies outside the shallow image too, the first digit already vanishes for every global divisor in this disk.

## The census

The existing [symmetric-power sieve](selmer_sieve.py) leaves 27 of 131,071 residue divisors in degree 16 and three of 262,143 in degree 17. The other disks force standard points, a permutation pullback with standard padding, or a cusp, or are excluded. A single closed point of either degree cannot occur in those disks. The independent counts use the bijection with the projective line on residue-field points through degree 17.

In degree 17 the three exceptional disks are coordinate permutations of one another. The cusp multiplicities are $1,2,2$, with one copy of each of three quartic places. In every projection the reduced divisor on $H$ contains eight fibers and one cusp. Both kernel dimensions before adjoining $W$ are eight. The shallow image contains $W$ and the deep image excludes it. The simultaneous equation allows precisely $000,011,101,110$ (in either bit order). At least one projection therefore lifts as eight full fibers plus an actual cusp. Above a cusp of $H$ lie only Fermat cusps, so this degree-17 rational divisor cannot be one closed point. The [Lean parity proof](ProjectionParity.lean) checks a linear functional on the seventeen columns and offset of one representative. It annihilates them and takes value one on each of the three global directions. The geometric lifting and the census are separate from this Lean proof.

In every one of the 27 degree-16 disks one projection consists of eight fibers without padding. The shallow and deep kernels both have dimension eight and both images exclude $W$. The full degree-16 projected divisor is invariant under the hyperelliptic involution.

## Recovering the coordinate swap

For a prime $p$ and an ordered Fermat point $P$ of degree $d<p-1$ on the torus, every one of its hyperelliptic projections $Q$ has the same residue field as $P$. In the chart with the denominator equal to one we have $x^p=(w-1)/2$, $y^p=-(w+1)/2$. Put $K=\mathbb Q(P)$, $L=\mathbb Q(Q)$ and $n=[K:L]$. For $a=x$ or $y$, choose integers $i,j$ with $ip+jn=1$. The element $(a^p)^iN_{K/L}(a)^j$ belongs to $L$ and has $p$th power $a^p$. Since $K$ cannot contain a primitive $p$th root of unity by its degree, this element equals $a$. The same uniqueness shows that two $K$-rational points with the same projection agree.

Suppose $P$ has degree 16 in one of the disks and $\tau$ exchanges the two numerator coordinates in its forced projection. The involute of $Q$ is the projection of a conjugate $P'$ of $P$. Its field is again $K$, since taking the involute preserves the residue field and the preceding argument applies to $P'$. Both $P'$ and $\tau P$ lie over it in $K$, so $P'=\tau P$. Thus $\tau$ preserves the full Galois orbit. The action of $S_3$ is free on degree-16 geometric points. A transposition-fixed torus point has two equal coordinates and degree 29 by Eisenstein for $T^{29}-2$. The projective eigenvectors of a 3-cycle lie over $\mathbb Q(\zeta_3)$. If a second transposition preserved the orbit, the whole $S_3$ would act freely on a set of size 16. Consequently the setwise stabilizer has order two. In taking the quotient by $S_3$, two conjugates have the same image precisely when they differ by an element of this stabilizer. The image therefore has degree eight and its residue field is the asserted quadratic subextension's base.

## An equivalent octic equation

Define $L_0(U)=2$, $L_1(U)=1$, $L_j(U)=L_{j-1}(U)-U L_{j-2}(U)$. **With the class-number assumption, a degree-16 point exists if and only if there is an algebraic number $u$ of degree eight such that $L_{29}(u)$ is a nonzero 29th power in $\mathbb Q(u)$ and $1-4u$ is a nonsquare there.**

Indeed, normalize the fixed coordinate to one and put $s=x+y$, $u=xy/s^2$. We have $s\ne0$, and $x/s,y/s$ are the roots of $T^2-T+u$, so $s^{29}L_{29}(u)=-1$. The automorphism interchanging $x,y$ fixes $s,u$, and $K$ is at most quadratic over $\mathbb Q(s,u)$ by the displayed quadratic. Its fixed field is therefore $\mathbb Q(s,u)$. The same norm and uniqueness argument as above gives $s\in\mathbb Q(u)$ because $s^{29}\in\mathbb Q(u)$. Conversely, if $L_{29}(u)=v^{29}$, take $s=-1/v$ and let $x,y$ be $s$ times the two roots of $T^2-T+u$. Then $x^{29}+y^{29}=-1$. Their field contains $u$ and $\sqrt{1-4u}=(x-y)/(x+y)$, hence has degree exactly 16. This converse construction uses no class-number hypothesis.

In particular the monic minimal polynomial $h$ of such a $u$ must satisfy $\operatorname{Res}(h,L_{29})\in\mathbb Q^{\times29}$ by taking the norm. This provides a rational filter for an octic search. The field power and nonsquare tests above are needed for the converse.

At a place of the octic field above 29 write $v(\pi)=1$, $e=v(29)\le8$. The recursion gives $L_{29}=1+29G$ for a monic integral $G$ of degree 14. For integral $u$, the local power condition holds precisely when $\bar G(\bar u)=0$. Indeed a 29th root of $1+29G(u)$ must reduce to one, and the polynomial $((1+\pi T)^{29}-1)/(29\pi)$ is integral and reduces to $T$. Hensel's lemma supplies the converse. The irreducible factors of $\bar G$ over $\mathbb F_{29}$ are $U$, $U-1$ and
$$
g_4=U^4+18U^3+10U^2+11U+17,\qquad
g_8=U^8+6U^7+9U^6+11U^5+8U^4+23U^3+4U^2+12U+12.
$$
Consequently if the primitive integral minimal polynomial has leading coefficient prime to 29, its monic reduction is one of just sixteen degree-eight products of these factors, allowing repetitions. For $v(u)<0$ its leading term instead gives $v(L_{29}(u))=e+14v(u)<0$. Divisibility by 29 forces $v(u)\equiv2e\bmod29$, hence $-v(u)\ge29-2e\ge13$. The 29-adic valuation of the primitive leading coefficient equals the sum of these pole orders weighted by the residue degrees, by multiplicativity of the polynomial Gauss norm. Thus a leading coefficient divisible by 29 is already divisible by $29^{13}$.

The [octic search](octic_equation.py) checks all primitive integral octics with positive leading coefficient and coefficient absolute values at most 28. The sixteen shapes leave 28,613 polynomials after removing zero constant terms and imprimitive coefficient vectors. None passes the rational norm power test, using $\operatorname{Res}(h,L_{29})/a_8^{14}$ for nonmonic $h$ with leading coefficient $a_8$. The subsequent [two-prime descent and trace enumeration](octic-descent.md) increases this bound to $3^{29}$ and restricts the reductions at 29 and 59 at every height.

Under the class-number hypothesis, the [earlier degree bounds](higher-divisors.md) now give $D(29)\in\{6,12,16,18,19,20,21,22,23,24\}$. A point of degree 24 is already known. Degree 16 and the remaining candidate degrees below 24 are open in this argument. The [degree-18 and degree-19 census](degree-nineteen.md) gives a nonic criterion in degree 18 and a four-factor rank obstruction in degree 19.

Run the [certificate](closed_disks.py) with Python, NumPy and python-flint from this directory. It enumerates the full census and prints the numeric inputs to the Lean representative.

    python closed_disks.py
    python octic_equation.py

In the pinned environment in ../thirteen/lean, run the following command.

    lake env lean ../../twentynine/ProjectionParity.lean
