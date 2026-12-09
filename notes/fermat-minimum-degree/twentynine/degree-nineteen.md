# Degrees 18 and 19 at exponent 29

Assume $\mathbb Q(2^{1/29})$ has odd class number, the hypothesis of the [binary descent](README.md). The following are computer-assisted proof drafts.

* Every degree-18 closed point of $F_{29}$ is preserved setwise by a transposition of its coordinates. Its existence is equivalent to the nonic power equation below.
* A degree-19 closed point forces rational rank one on the Jacobian of $H:s^2+s=t^{29}$, and rational rank at least four on each $A_r=\operatorname{Jac}(v^{29}=t(1-t)^r)$ for $r=2,3,4,8$. In particular it forces rank at least 99 on the full Fermat Jacobian.

The [four possible rational logarithm spaces](degree-nineteen-compatibility.md) also show that a degree-19 point excludes degree six and permits at most one degree-twelve point.

The [ordered specialization theorem](ordered-specialization.md) restricts this degree-19 point to three possible reductions, identical at 29 and 59. In degree 18 the nonic parameter must have primitive coefficient height greater than $3^{29}$.

## Lifting with two projected logarithms

Use the three rational logarithms $E_i$ on $H$, with coordinate $i$ as denominator and the cyclically next coordinate as numerator. Each lies on the single allowed binary descent line with primitive first digit $W=8790$, or vanishes. A transposition fixing $k$ exchanges $a=k+1$ and $b=k+2$ modulo three. It acts on the three projected classes as the negative of that coordinate permutation, since reversing the numerator induces the hyperelliptic involution. Thus the projected pair $(E_k,E_a+E_b)$ is zero on each full transposition fiber. Standard padding consisting of rational cusps and copies of the standard quadratic pair has zero projected logarithms.

Remove as many full transposition fibers as possible from the residue divisor. On a ramified geometric residue use multiplicity two, including the fixed cusp. Let $s$ be half the total degree removed. The family of fibers has $s$ binary parameter digits at each successive depth; they inject into the digits upstairs by the [Weierstrass preparation argument](higher-divisors.md#fitting-several-quotient-fibers-in-a-residue-disk). At the fixed cusp an integral invariant parameter is the product of a uniformizer with its transform under the involution, of special-fiber order two. At a free orbit one uses the ordinary parameter on a sheet. The unramified descent of the parameters also covers the case when the involution exchanges Frobenius conjugates of the same place.

Project the shallow and deep digit matrices for $F_{29}$ to the pair by keeping block $k$ and adding blocks $a,b$. Adjoin a copy of $W$ in each of the two output blocks. If the simultaneous first-digit equation already forces the projected pair of digits to vanish, omit both directions at the shallow step. With standard padding the family provides a matching initial reference with zero projected logs. If both kernel dimensions modulo the allowed directions equal $s$, all successive parameter digits are exhausted by this family. Its limit equals the divisor. Positive standard padding precludes a single closed point in these degrees. We also use the [single-projection test and field recovery](closed-disks.md) before applying this test.

| Degree | Residue divisors | Disks left by the earlier sieve | Refined result on those disks |
|---:|---:|---:|---|
| 18 | 524,287 | 145 | 133 force a transposition, 12 exclude a closed point |
| 19 | 1,048,575 | 67 | 66 exclude a closed point, one remains |

Fourteen additional degree-18 disks in the earlier sieve allow a complete permutation pullback of degree 18. Such a pullback is already invariant under all three transpositions. Every other earlier disposition excludes a single closed point in these degrees. The census uses all effective residue divisors, including clusters with multiplicities. [Replay the census](subgroup_disks.py)

For degree 18, define $L_0=2,L_1=1,L_j=L_{j-1}-uL_{j-2}$. A degree-18 point exists precisely when there is $u$ of degree nine such that $L_{29}(u)$ is a nonzero 29th power in $\mathbb Q(u)$ and $1-4u$ is a nonsquare there. Indeed in the chart with the fixed coordinate one put $s=x+y$, $u=xy/s^2$. The transposition acts nontrivially because equal torus coordinates give degree 29. Its fixed field is $\mathbb Q(u,s)$ and is quadratic below the point field. From $s^{29}L_{29}(u)=-1$, the norm and uniqueness argument in the [octic proof](closed-disks.md#an-equivalent-octic-equation) gives $s\in\mathbb Q(u)$. Conversely multiply the roots of $T^2-T+u$ by $-1/v$ when $v^{29}=L_{29}(u)$. They generate an extension of exact degree 18. Only the forward implication requires the class-number assumption.

## The remaining degree-19 disk

Its divisor consists of one copy of each rational cusp, two copies of the unique quadratic torus place, and one copy of each of the three quartic places. The three cusps and the double quadratic pair give seven standard geometric points of padding. The quartic places form a full permutation pullback from one degree-two place on $Y=F_{29}/S_3$. In particular a single closed point of degree 19 cannot itself belong to the resulting two-parameter family.

The joint shallow mask can only be zero. Before adjoining any global directions the shallow and deep matrices both have kernel dimension two, exactly filled by this family. Hence a putative point agrees modulo four with some member of the family. If it could be fitted at every depth, compactness of the local family would place it in the family. At its first departure, at depth $h\ge2$, subtract a family member agreeing modulo $2^h$. A zero deep mask would allow matching another digit. The three possible nonzero joint masks are $011,101,110$. This proves that at least one rational logarithm on $H$ is nonzero, so its Jacobian attains the descent rank bound of one.

Fix $r$ and let $f$ denote the map to the cyclic quotient, with $I$ the point above infinity. The six images $(f\sigma)_*D$ of the rational divisor $D$ have rational classes after subtracting $19I$. The fitted local reference is invariant under all permutations (including its padding), so it disappears from every difference between these six images. To obtain the leading differences, apply the six differential matrices to the displacement of the degree-19 divisor at the departure digit, and subtract the first image from each of the others. At $h\ge2$ integration agrees with the differential modulo $2^{h+1}$. In the basis of the [cyclic rank certificate](../sextic-points/rank29.md), the reduced form in a local chart is $x^{w_a-1}y^{w_b-29}\,dx$ with the weights permuted accordingly. At the double quadratic cluster one also takes its first Taylor coefficient with $dy/dx=(x/y)^{28}$ in characteristic two. Traces give the rational binary matrix. For each of the three possible nonzero masks there are four possible displacement vectors. Every vector yields two independent normalized log differences on every $A_r$.

Two additional directions are obtained as follows. One is the known rational class $G$ of the standard quadratic pair minus $2I$. The other is $E=f_*D-19I$. Take the mod-four reference fitted above. The cuspidal contributions are torsion, the double quadratic contribution is $2G$, and the full degree-twelve permutation pullback contributes the class $D(V)$ from a lift $V$ of the quadratic place on $Y$. A change of this reference by a class in $K_2$ has logarithm in $4\mathbb Z_2^{14}$. Thus the normalized digit $565\log(E)/2\bmod2$ agrees with that for $D(V)$: the digit of the contribution $2G$ vanishes, since $565G$ is in $K_1$ up to torsion and its log is even. As in the earlier certificate compute the desired digit by doubling $565D(V)$ after a cuspidal shift into $K_1$ and taking its digit at depth two. All four lifts of $V$ modulo four are included.

| $r$ | Digit for $G$ | Possible digits for $E$ |
|---:|---:|---|
| 2 | 11087 | 9812, 7519, 3640, 13619 |
| 3 | 9075 | 6221, 10075, 8589, 7835 |
| 4 | 9313 | 10577, 13505, 7515, 203 |
| 8 | 13875 | 15338, 9371, 716, 7613 |

In every case these two digits together with the differences span dimension four modulo two. The scaled log vectors lie in the rational Mordell–Weil logarithm span over $\mathbb Q_2$, so four independent reductions imply rational rank at least four. This argument needs no divisibility of the classes in the global Mordell–Weil group. The [rank verifier](../sextic-points/nineteen29.py) reconstructs the matrices, the preimages and the anchor digits. The correspondence between the local computation and rational rank is a manuscript proof.

The isogeny for $Y$ gives rank at least 16. For the whole Fermat Jacobian the rational cyclic quotients provide three copies of $\operatorname{Jac}(H)$ and six copies of each $A_r$, by the decomposition into the 27 character lines and their permutation orbits. The lower bound is $3+6\cdot16=99$. The published upper bound on $A_2$ forces its rank to equal four. In particular, a rank upper bound of three on any one $A_r$ suffices to exclude degree 19. The [central derivative criterion](../sextic-points/rank29.md#from-one-nonzero-derivative-to-rational-rank-one) would then exclude degrees 6, 12 and 19 at once for any one of $r=3,4,8$, with its own analytic hypothesis. [Isogenies](permutation-quotient.md#rank-from-cyclic-quotients) · [Rank upper bound](../sextic-points/rank29.md)

From the parent notes directory, with the same Python dependencies as the earlier sieve, run

    python twentynine/subgroup_disks.py
    python sextic-points/nineteen29.py
