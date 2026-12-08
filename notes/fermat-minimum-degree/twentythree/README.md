# Low-degree points at Fermat exponent 23

The genus-eleven quotient $H:v^{23}=t(1-t)^3$ has Mordell–Weil rank exactly two over $\mathbb Q$. The two explicit classes below determine the binary congruence conditions used by all six permutations of the Fermat coordinates. Every rational effective divisor of degree at most seventeen on $F_{23}$ is supported on its three rational cusps and the single quadratic point $T_0$ represented by $(\omega:\omega^2:1)$, where $\omega^2+\omega+1=0$. This proves $D(23)=18$ in the computer-assisted argument. It uses the published quotient rank bound and is independent of a uniform $abc$ hypothesis. Independent mathematical review is outstanding.

## A rational logarithm direction

On $Z=1$, use the quotient $H:v^{23}=t(1-t)^3$ with $t=-x^{23}$ and $v=xy^3$. Its Jacobian has rational rank at most two. Indeed for $(a,b,c)=(1,3,-4)$ the criterion $-2abc\,q(a^a b^b c^c)$ is $7\bmod 23$, a nonsquare, where $q(z)=(z^{22}-1)/23\bmod 23$ on 23-adic units. This is the wild non-split case of the rank bound after Theorem 1.6. We use the six maps obtained by permuting the Fermat coordinates. [McCallum–Tzermias](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf)

Write $I$ for the point of $H$ above infinity and $B$ for the image divisor of $T_0$. At one geometric point of $B$ we have $t=1+\omega$, $v=\omega$. Put $N=667$ and $U=t^2-t+1$, a parameter at each point of $B$. The following calculation produces a rational class $W=N[B-2I]$ in the first congruence kernel of $\operatorname{Jac}(H)$ at 2.

Use the functions
$$
v^j(1-t)^{-\lfloor3j/23\rfloor}t^e U^i,
\qquad 0\le j<23,\quad 0\le e\le1,\quad i\ge0,
$$
with pole order $4j-23\lfloor3j/23\rfloor+23(e+2i)\le2N$ at $I$. They have no other poles. At the point over $t=1$, the orders of $v$ and $1-t$ are 3 and 23. The pole orders at $I$ are distinct, first by reduction modulo 23 and then by the parity of $e$. Expand at $B$ modulo two in $U$ over $\mathbb F_4$. Binary elimination on the first $N$ coefficients gives a one-dimensional kernel. Its nonzero section therefore cuts $NB$ on the special fiber, by the pole bound and conjugation. This construction replaces the Hermitian tangent sections used at exponent 19.

Lift its coefficients as zeros and ones, calling the function $G$. For $b=1,2$, set $L=bN$, and use precision $4b$. The principal part comparing $G^b$ with $U^L$ gives, against a differential $f(U)dU$, the binary coordinate
$$
\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}[U^{L-1}]
\frac{(G^b\bmod U^L)/(2b)}{(G^b\bmod2)/U^L} f(U)\pmod2 .
$$
This is the square-zero comparison and Serre duality calculation in the [exponent-19 proof](../nineteen/fermat-nineteen-exact.pdf). For $i+j+k=23$, $i,j,k>0$, $j\equiv3i\bmod23$, the Fermat adjunction forms pulled back from $H$ have $f=x^{i-23}y^{j-23}$ modulo two in this chart, since $dU/dt=1\bmod2$. The code gets binary vectors 1399 for $W\bmod4$ and 1789 for $2W\bmod8$, least significant bit first in order of increasing $i$. In particular the saturated rational logarithm space contains a primitive vector reducing to 1789, by taking $\log(2W)/4$.

## The seven residue disks

Raising to the 23rd power is bijective over both $\mathbb F_2$ and $\mathbb F_4$. The degree-two residue divisors are the six unordered rational cusp pairs with repetitions and $\overline T_0$. Each has a rational lift $D_0$ on the same support. Suppose a rational divisor differs from it, and write its signed elementary displacements in each cluster of multiplicity $m$ as $2^s z_1,\ldots,2^s z_m$ where $s\ge1$ is maximal across the joint tuple and some digit is odd.

In the local parameter $u$ centered at the specified lift, the first digit of the integral of $f(u)du$ on the difference, after division by $2^s$, is the trace of
$$
\sum_{j=1}^{m}[u^{j-1}]f\,\bar z_j
+\mathbf 1_{s=1}\sum_{j=1}^{m}[u^{2j-1}]f\,\bar z_j^2 .
$$
Expand $-2^{-s}\log(1+2^s\sum z_j T^j)$ and pair the coefficients with the differential. Terms of total degree three and higher vanish modulo two. For $s=1$ the surviving quadratic term is a square over the residue field. This calculation includes ramified quadratic lifts. In the Fermat chart the form is $x_{\rm free}^{w_{\rm free}-1}x_{\rm dep}^{w_{\rm dep}-23}du$ modulo two, with $w$ the permuted triple.

All six projected integral vectors must belong to the saturated rational logarithm space. For each of the seven disks, each of its three nonzero binary displacement vectors, and each of the two depth cases, their joint binary rank with 1789 is at least three. This contradicts the rank bound. Fermat's last theorem handles rational points. The section $X+Y+Z=0$ supplies the upper bound by removing the three simple cusps and the two simple primitive-cube-root points from its degree-23 intersection.

## Cubic points

Over each of $\mathbb F_2$, $\mathbb F_4$, and $\mathbb F_8$, raising to the 23rd power is bijective. There are fifteen effective degree-three divisors on the special fiber over $\mathbb F_2$. Thirteen are supported on the rational cusps and $\overline T_0$. For each of these, test the seven nonzero joint digits in the two depth cases by the preceding integral formula. Of 182 tests, 180 give rank at least three. Both surviving tests have one copy of each rational cusp and all three leading digits equal to one.

### The three-cusp disk at every depth

The three points are individually rational over $\mathbb Q_2$ since their reductions are distinct and rational. Let $2^s u$ be the free coordinate at the cusp $X=0$, with $s\ge1$ and $u$ odd. The free coordinates at the two other cusps are divisible by $2^s$. Compare the identity permutation with the one interchanging $Y$ and $Z$. Divide the integral vectors by $2^s$ and take the columns $(1,3,19),(2,6,15),(3,9,11)$. Up to a common sign per row, these rows reduce modulo $2^{s+1}$ to

$$
(u,-2^{s-1}u^2,0),\qquad (u,2^{s-1}u^2,0).
$$

Indeed in the ordered chart at $X=0$ with $Z=1$, the dependent coordinate is $-(1+x^{23})^{1/23}$. The leading coefficient of the form in a column $(i,j,k)$ is $(-1)^{j-23}$, and the next powers of $x$ in the integral have exponents $i+23l$ with $l\ge1$. The signed chart change is common to all columns in a row. Interchanging $Y,Z$ preserves the sign of the first leading coefficient and reverses that of the second. At the other cusps the initial integration exponents in these columns belong to $\{3,6,9,11,15,19\}$. All coefficients before integration are 2-adically integral by the binomial expansion with exponent in $\mathbb Z_2$. A normalized term of integration exponent $k$ has valuation at least $(k-1)s-v_2(k)$. This is at least $s+1$ for $k=3$ and for every $k\ge5$. This also handles the third column at $X=0$.

The third entry of the known primitive row, whose binary encoding is 1789, is odd. Hence the determinant of the three rows has valuation exactly $s$, as its residue is $2^s u^3$ times that odd entry up to sign. This contradicts the rational logarithm rank bound. [Lean verification of the determinant and its nonvanishing](ThreeCusps.lean)

### The two closed cubic places

Write $\mathbb F_8=\mathbb F_2[\alpha]/(\alpha^3+\alpha+1)$. The two remaining divisors have representatives $x=\alpha$ and $x=1+\alpha$ and $y=1+x$. Every lift is unramified over $\mathbb Q_2$ because the residue divisor is reduced and separable. There are eight possible lifts of $x$ modulo four for each place. For each permutation set $t=-(X/Z)^{23}$ in the permuted coordinates. Its residue has degree three. Let $Q$ be its monic minimal polynomial over $\mathbb F_2$, lifting the coefficients as zeros and ones in $\mathbb Z$, and center the calculation at the unique unramified lift with $Q(t)=0$ in this residue disk. The unit $v$ is determined by $v^{23}=t(1-t)^3$ because 23 is prime to 7.

Set $N=2001$. The same section calculation, now with $e=0,1,2$, $U=Q(t)$ and pole bound $4j-23\lfloor3j/23\rfloor+23(e+3i)\le3N$, finds and verifies a section cutting $N$ times the cubic place on the special fiber. The pole bound and conjugation suffice for this assertion. In particular $N[(\pi\sigma)_*D-3I]$ is in the first congruence kernel. Use the preceding square-zero residue formula at level one with differential coefficient $x^{i-23}y^{j-23}/Q'(t)$ modulo two. Its trace is invariant under replacing the center by a Frobenius conjugate. For the actual lift the difference from the center contributes the trace of this differential coefficient at the residue point times $Q(t_{\rm actual})/2$. Here $N$ is odd. The script computes the six permuted $t_{\rm actual}$ directly modulo four for all sixteen lifts.

For a rational divisor all six classes belong to $J(\mathbb Q)\cap J_1$, as does the known quadratic class $667[B-2I]$. The image of this subgroup in the elementary abelian quotient $J_1/J_2$ has dimension at most two, using the rank bound and the absence of rational 2-torsion on the Fermat quotient. [Tzermias, §2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2473FC3A5FDDFD3418414308F9C7E1AE/S0010437X9700016Xa.pdf/torsion_in_mordellweil_groups_of_fermat_jacobians.pdf)

All sixteen lifts give rank at least three when tested with 1399, the graded image of that quadratic class. As a control, the same routine applied to the six actual permutations of $T_0$ recovers 1399 each time, even with $U=t^2+t+1$ in place of the earlier $t^2-t+1$. This exhausts the cubic residue divisors and proves the asserted exclusion in characteristic zero.

## A quintic section determines the rank

On $H$ set $u=v^8/(1-t)$. Then $u^3=vt$, $ut=u-v^8$, and $u^4-uv+v^9=0$. Intersect this last model with the rational section $u=v-v^{-1}$. Clearing denominators gives

$$
v^{13}+(v^2-1)^4-v^4(v^2-1)
=(v^5+v^3-v^2-v+1)(v^8-v^6+v^5+2v^4-2v^3-2v^2+v+1).
$$

The first factor is irreducible modulo two. Its root $v$ gives a closed point $E$ of degree five on $H$ by $t=u^3/v$. Indeed $u,v$ are nonzero and $1-t=v^8/u$, so $v^{23}=t(1-t)^3$. The quintic residue field is generated by the coordinate $v$. [Lean algebra for the section and map](QuinticSection.lean)

Let $J_j$ denote the kernel of reduction of $J(\mathbb Z_2)$ modulo $2^j$. For $N=2001$ the class $P=N[E-5I]$ belongs to $J_1$ by the same special-fiber section calculation, now with $U=Q(t)$, $0\le e<5$ and pole bound $4j-23\lfloor3j/23\rfloor+23(e+5i)\le5N$. Here $Q=1+t+t^3+t^4+t^5$ lifts the minimal polynomial of the residue of $t$. For the actual quintic lift the first change-of-center correction is $\mathrm{Tr}(d f_0)$, where $d=Q(t)/2\bmod2$ and $f(U)dU=(f_0+f_1U+\cdots)dU$ is the differential. For the doubled class modulo eight the correction is $\mathrm{Tr}(d f_0+d^2 f_1)$, obtained by integrating from $0$ to $2d$, multiplying by $2N$, and dividing by four. Higher terms have even coefficients after that division. These corrections use only the actual section modulo four.

| Rational class | Class in $J_1/J_2$ | Doubled class in $J_2/J_3$ |
|---|---:|---:|
| $667[B-2I]$ | 1399 | 1789 |
| $2001[E-5I]$ | 1071 | 1797 |

The encoding and differential basis are those above. The independent vectors in the first column span the rational image there by the published rank bound and odd rational torsion. In the second column each vector is also the reduction of the integral logarithm of its doubled class divided by four, since the logarithm on $J_2$ agrees to first order modulo eight. Their independence proves that the Mordell–Weil rank equals two. They span the reduction of the lattice obtained by intersecting the rational $2$-adic logarithm space with $\mathbb Z_2^{11}$, since the intersection is saturated and has rank two. These are statements about two binary spaces. Integral generators of the full Mordell–Weil group are unnecessary here.

## Testing symmetric powers with the two planes

For residue degrees $n\le10$, the 23rd power map permutes $\mathbb F_{2^n}$, so the point counts through degree ten agree with those of the projective line. At a place of degree $n$ and multiplicity $m$, use the signed elementary coefficients $c_j$ of the lifted cluster in a smooth free coordinate centered at a fixed unramified lift. This is a smooth disk with $nm$ binary coordinates per digit. Factoring the special-fiber divisor into distinct places separates these clusters over the unramified extensions, including for ramified characteristic-zero divisors. For displacement divisible by $2^s$, its linear map on $J_s/J_{s+1}$ pairs $c_j/2^s\bmod2$ with the trace of the coefficient of the differential of degree $j-1$. Indeed the ratio of the displaced and centered monic polynomials changes the divisor's transition function to first order by the corresponding polar part. This uses the square-zero Picard quotient even when $s=1$. For $s\ge2$ the result also equals the leading logarithm digit. Applying all six permutations gives the columns used in the script.

For a residue divisor on the cusps and $\overline T_0$, subtract its exact characteristic-zero lift with those multiplicities. If any displacement is nonzero, take its first nonzero joint digit. When $s=1$ all six corresponding rows must be in the first plane. For $s\ge2$ they must be in the second. The code verifies that the column map has trivial kernel after reduction by either plane on each such disk. Hence the reference lift is unique.

For every other disk, take unramified lifts of its individual higher-degree places by lifting the free coordinate and solving the Fermat equation. Subtract the rational cusps and copies of $T_0$ in the reference and use $I$ as the reference for the remaining degree on $H$. Multiplying each projected class by $N$ puts its reduction at the origin: the Riemann–Roch sections certify this at each required higher-degree place. The six reference rows modulo four are then the sum of the higher-degree offsets with odd multiplicity. All admissible displacements solve the resulting binary affine system modulo the first plane.

In the only higher-degree disks surviving this step for degree six, the two cubic places occur separately with multiplicity two, and the permitted digit is zero. Their next offsets are the doubled first offsets. In a transition function $1+2h$, squaring gives $1+4(h+h^2)$ modulo eight. Thus on dual coordinates the map on a row $z$ sends its entry at a differential $w$ to $z_w+z_{Cw}$, interpreting a zero Cartier image as zero. For the weight $w=(i,j,k)$ the Cartier image has weight $12w\bmod23$ in least positive residues if these sum to 23, and vanishes otherwise. To verify the formula on the Fermat curve, write the differential on the unit chart as $x^{i-1}y^{j-23}dx$ up to a common unit reducing to one. For odd $j$ the $y$ exponent is even. For even $j$ use $y^{j-23}=y^{j-46}(1+x^{23})$. In either case retain the odd powers of $x$, subtract one from the exponent and halve the exponents of the square factor. This is the Cartier operator in the separating coordinate $x$. Pullback from $H$ commutes with Cartier. Both affine systems for the next displacement are inconsistent modulo the second plane.

Of the 127 degree-six residue divisors, 50 have a unique standard lift, 75 are excluded modulo four, and two are excluded modulo eight. In degree seven the same calculation isolates 70 standard lifts, excludes 179 disks modulo four, and excludes the last six modulo eight. Each of these six consists of a doubled cubic place and one rational cusp. All 255 degree-seven disks are accounted for. In degree eight the 511 disks divide into 95 isolated standard lifts, 399 exclusions modulo four, and 17 exclusions modulo eight. The last group consists of doubled cubic places with degree-two standard padding (14 disks) and doubled quartic places (three disks). A smaller rational effective divisor can be padded with rational cusps to reach degree eight. As a positive control, the script separately lifts all five simple residue places of the actual degree-18 residual line divisor modulo four; all six total rows give the expected 1399. [Rank witnesses and exhaustive sieve](rank_sieve.py)

## The degree-eleven reduction and the quotient group order

The order of two modulo 23 is eleven. Over $\mathbb F_{2048}$ the nonzero 23rd powers are precisely the 89th roots of unity. In $\mathbb F_2[T]$, the gcd of $T^{89}+1$ and $(T+1)^{89}+1$ is one. Thus the Fermat curve over this field has exactly 69 points, all cusps, yielding six closed degree-eleven cusp places besides the three rational cusps. For the quotient $H$, the gcd of $(T(1+T)^3)^{89}+1$ and $T^{2048}+T$ has degree 66. The three branch points and 23 points above each of those 66 parameters give 1521 points. In every degree from one to ten both curves have $2^j+1$ points.

The genus-eleven quotient therefore has zeta numerator $1-48T^{11}+2048T^{22}$: the first ten point-count corrections vanish, the eleventh coefficient is $(1521-2049)/11=-48$, and the rest follow by the functional equation. Thus $\#J_H(\mathbb F_2)=2001$, a squarefree order. The same odd multiplier used by the section calculations works at every residue degree. For the full Fermat curve, through degree 17 the only nonzero correction to the logarithm of the projective-line zeta function is $-180T^{11}$, by the order of two modulo 23 and the count of 69. Hence the number of rational special-fiber divisors in degree $11\le d\le17$ is $(2^{d+1}-1)-180(2^{d-10}-1)$. These residue counts alone do not classify characteristic-zero lifts.

## Short principal divisors for the first congruence digit

For every full-degree nonbranch parameter $a\in\mathbb F_{2^n}$ used here, with $11\nmid n$, there is exactly one quotient point over $t=a$ in the same finite field. Let $C_a$ be the unramified orbit with $Q_a(t)=0$, where $Q_a$ lifts the binary minimal polynomial of $a$ using coefficients zero and one. Its first digit is the image of $2001[C_a-nI]$ modulo four in the first congruence kernel.

One can often obtain this digit from a principal divisor of much smaller degree than $2001n$. Search among sums $g$ of monomials $t^e v^j/(1-t)^{\lfloor3j/23\rfloor}$ with $0\le j<23$. They have no finite poles, and their pole orders $23e+4j-23\lfloor3j/23\rfloor$ at $I$ are distinct. The search imposes $g(a)=0$ by linear algebra over $\mathbb F_2$. Keep a section only if its distinct known zero orbits, including the target, have degrees summing to its largest pole order $m$. This proves that every zero is simple and accounts for the full zero divisor. Lift the coefficients and use Hensel's lemma at each zero. The resulting divisor in characteristic zero is principal after subtracting $mI$, again by the pole count. For the 21 unit orbits of degrees two through six, the verifier checks 21 explicit sections of pole order at most 31. Their simple zero divisors give a full-rank binary system for the 21 unknown digits. For a target of higher degree, all other orbits in the selected relation have strictly smaller degree. The original Riemann–Roch calculation supplies a digit whenever the search returns no relation.

Write $\delta=(t_g-t_0)/2\bmod2$ at one such point, where $t_0$ is the canonical lift and $t_g$ the root of $g$. Newton correction gives $\delta=(g(t_0)/2)/g'(a)\bmod2$, with derivative along the quotient. For a monomial its logarithmic derivative in characteristic two is $(e+j)/a+(j+\lfloor3j/23\rfloor)/(1+a)$. The shift in the digit pairs each adjunction form with $\operatorname{Tr}(\delta x^{i-23}y^{j-23})$, with $x^{23}=a$, $y^{23}=1+a$ in the residue field. The multiplier 2001 is odd. The sum of the shifted digits is zero by principality, determining the target digit. For the modulo-four arithmetic the pair $(a,b)$ represents $[a]+2[b]$ using Teichmüller lifts. Addition has second digit $b+d+\sqrt{ac}$ and multiplication has second digit $ad+bc$ for inputs $(a,b),(c,d)$. These follow from the two length-two Witt polynomials (equivalently square the Teichmüller sum of the square roots modulo four). The first Fermat coordinate uses the same polynomial-basis lift as the long calculation. [Principal divisor search](short_sections.py) · [Modulo-four arithmetic](mod_four.py)

## The first nonrational cusp disks

There are two Frobenius orbits of primitive 23rd roots in $\mathbb F_{2048}$, exchanged by inversion. They give six degree-eleven cusp places on the three axes. A simple degree-eleven cluster is a point over the unramified extension of $\mathbb Q_2$ of degree eleven, with its conjugates. Indeed the reduced divisor has eleven distinct geometric points, so its finite flat family near that residue has étale special fiber and is finite étale. Its cusp center $C$ uses the corresponding 23rd root of unity. Under every quotient projection the center divisor maps to eleven copies of a rational branch point. Thus, for a rational Fermat divisor in such a disk, subtracting its center puts every projected logarithm in the known rational rank-two logarithm space. The same holds after subtracting a rational cusp as additional padding. An exactly undeformed degree-eleven cusp cluster cannot occur in a rational effective divisor of degree at most twelve, since each nonrational cusp has global orbit degree 22.

Move the large cluster to $x=0$ by permuting the Fermat coordinates. Write $x=2^s u$ with $u$ a unit and $s\ge1$. If $y(0)=\xi$, then $y=\xi(1+x^{23})^{1/23}$. The weight $(i,j,23-i-j)$ differential is, up to an integral constant unit, $x^{i-1}y^{j-23}dx$. Each integral from the cusp therefore begins with $\xi^{j-23}x^i/i$. The term of exponent $i+23h$ for $h\ge1$ has strictly larger valuation, since its binomial coefficient is 2-adically integral and $23h>v_2(i+23h)$ for $i\le21$. After taking the trace the coordinate has valuation at least $L_i(s)=is-v_2(i)$, and its digit at that valuation is $\operatorname{Tr}(\bar\xi^{j-23}\bar u^i)$. Integration is on the six permuted charts, and agrees with the abelian logarithm of the divisor difference. The integral basis of forms can be taken to be the actual invariant Fermat monomial forms: the deck group has odd order and the invariant forms descend across the étale cover. Permutation changes at most the sign of the homogeneous adjunction form before reordering its weights; this preserves binary digits.

In each projection the possible leading binary vectors of a nonzero rational logarithm are 1789, 1797 and their XOR. If the eleven coordinate valuations have lower bounds $L_i$, the whole vector has valuation at least $H=\min_b\max_{i\in\operatorname{supp}(b)}L_i$ over these three vectors. Each coordinate whose lower bound is below $H$ must therefore have zero digit at that lower bound. For the single cusp cluster this gives 46 distinct trace tests at $s=1$ and 48 at $s=2,3,4,5$. For $s\ge5$ the ordering of $is-v_2(i)$ is strictly increasing in $i$, so $s=5$ covers every larger depth. For both choices of cusp orbit the tests exclude each of the 2047 possible nonzero $\bar u$.

In degree twelve the padding can only be one of the three rational cusps. If it moves by a parameter of valuation $t\ge1$, its leading digit on weight $l$ at its own vanishing coordinate is one, with valuation $L_l(t)$, since all its unit residues are in $\mathbb F_2^\times$. For each form take the smaller of its two valuation bounds. Where these agree the two leading digits add. Apply the same rank-plane test. If the padding does not move, use the single-cluster test.

It suffices to test $1\le s,t\le252$ for all positive *integer* depths. Fix every comparison between the forms $is-v_2(i)$ and $lt-v_2(l)$, including comparisons within each of the two groups. Each fixed sign gives closed integral inequalities by replacing a strict gap by a gap of at least one. Together with $s,t\ge1$ their region is a pointed planar polyhedron. Coefficient absolute values are at most 21 and right-hand sides have absolute value at most five. Every vertex coordinate has absolute value at most 210 by the two-by-two determinant formula. Every primitive extreme recession ray is a nonnegative integer vector with coordinates at most 21, perpendicular to an active boundary (including axis directions). A point in this polyhedron is a convex combination of vertices plus a nonnegative linear combination of at most two such rays. For an integer point subtract the integer parts of those ray coefficients times their primitive vectors. This preserves integrality and membership and leaves both coordinates at most $210+2\cdot21$. Thus every nonempty integral comparison pattern occurs in the checked square. In every pattern all candidate unit digits are excluded. [Cusp orbit certificate](cusp_orbits.py)

## Exhaustive counts in degrees nine through twelve

| Degree | Isolated standard | Excluded modulo 4 | Excluded modulo 8 | Excluded modulo 16 | Nonrational cusp disks excluded globally | Total |
|---|---:|---:|---:|---:|---:|---:|
| 9 | 125 | 863 | 35 | 0 | 0 | 1023 |
| 10 | 161 | 1815 | 71 | 0 | 0 | 2047 |
| 11 | 203 | 3581 | 125 | 0 | 6 | 3915 |
| 12 | 252 | 7161 | 218 | 2 | 18 | 7651 |

The two disks requiring modulus sixteen consist of four copies of a cubic residue place. Their first two displacement digits must both be zero by column independence. In the next system the reference term is the first digit of the doubled class after one more doubling. For $1+4h$, squaring gives $1+8h$ modulo sixteen, so this digit is unchanged. The resulting two affine systems are inconsistent. The degree-twelve total also follows from the zeta count $8191-180(4-1)$. Adding rational cusps embeds each smaller effective divisor into the tested degrees.

## A missing tangent coefficient in degrees thirteen and fourteen

A rational cusp with multiplicity at least thirteen has no linear coefficient for the thirteenth signed elementary displacement $c_{13}$ in any of the 66 forms. To see this, let $x$ vanish at the cusp and solve for the other affine coordinate. Up to a constant unit, a weight $(a,b,23-a-b)$ has the expansion
$$
 x^{a-1}(1+x^{23})^{(b-23)/23}\,dx .
$$
Write $A_l$ for the vector of coefficients of $x^{l-1}dx$ in all the forms, including the actual chart units. The list of weights has no $a=13$. The verifier checks that, after removing the zero column, the other jets of the full divisor are independent modulo both rank planes. Consequently if the first nonzero joint elementary displacement has depth $s$, it occurs only in $c_{13}$ at that depth. Every other coefficient belongs to $2^{s+1}\mathbb Z_2$ (or its unramified analogue).

Choose an integral linear combination of the 66 forms annihilating the six rational logarithm spaces and *all* first-order jets. This includes the jets at any other support point. To choose its reduction one may take any binary functional annihilating those columns and the deep plane. Indeed the nonzero columns together with integral bases of the six logarithm spaces are independent modulo two. They extend to an integral basis over $\mathbb Z_2$, so the functional lifts with the stated exact annihilations.

For roots of $1+\sum c_j T^j=\prod(1-x_rT)$, the sum of primitives pairs the coefficients of the differential with $-\log(1+\sum c_j T^j)$. In total degree two the pure $c_{13}^2$ term pairs with $A_{26}/2$. Every contributing weight has $a=3$ and $b-23$ even, so $A_{26}$ is even. Its half reduces in each such row to $(b-23)/2\bmod2$. Mixed quadratic terms have integral coefficient and contain a further factor of two. Squares of other elementary coefficients have valuation at least $2s+1$ after division by two. Terms of total degree three have valuation at least $3s$. Terms of degree $k\ge5$ have valuation at least $ks-v_2(k)>2s$. The only further possible digit at depth $2s$ is the pure fourth power when $s=1$, contributing $A_{52}$ modulo two. Only $a=6$ occurs there, with coefficient $\binom{(b-23)/23}{2}$. Constant signs and odd units do not affect these binary digits. The verifier finds both $A_{26}/2$ and $A_{26}/2+A_{52}$ outside the span of the deep plane and the first-order jets modulo two. Choose the lifted annihilator separating the relevant vector. Its integral has a nonzero digit at depth $2s$, contradicting rationality. This isolates all three singular standard disks in degree thirteen and all nine in degree fourteen. [Higher-order verifier](special_disks.py)

## The eleven-point cusp with two or three additional points

Place the large cusp orbit on $x=0$ by symmetry, and write its free coordinate as $2^s u$ as above. An undeformed cusp cluster is globally impossible in the degrees considered. In a standard padding disk the exact reference padding has rational support as a divisor. Before depth $s$, the large cluster has zero Picard displacement, and the standard padding columns are independent modulo the rank planes. Thus every signed elementary coefficient in the padding is divisible by $2^s$. At depth $s$, allow the eleven binary components of $u$ as unknowns. Their Picard columns are the traces at weight one, since this is the first variation of the divisor. Use the first plane for $s=1$ and the deep plane thereafter. A padding column independent of all other columns and the plane forces that bit to vanish. When every bit of a coefficient vanishes write $\epsilon_j=1$, and otherwise put $\epsilon_j=0$. The resulting bound is $v_2(c_j)\ge s+\epsilon_j$.

For a cluster of multiplicity $m$ let $M_l=\sum x_r^l/l$, with $x_r$ the free-coordinate displacements from its center. In the expansion of the negative formal logarithm above, a monomial of length $k$ contributing to $M_l$ has valuation at least
$$
 ks+\sum_{t=1}^k\epsilon_{j_t}-v_2(k),\qquad \sum j_t=l,\quad 1\le j_t\le m .
$$
The verifier takes the minimum over all compositions, using dynamic programming. Over the unramified quadratic center use both trace components of each $M_l$. At a rational cusp only the weights $a\equiv l\pmod{23}$ with $a\le l$ contribute to the column of $M_l$. The entries are signed unit multiples of $\binom{(b-23)/23}{(l-a)/23}$. The verifier divides this vector on the retained rows by its common power of two and adds that valuation to the bound for $M_l$.

At each level $h=is-v_2(i)\le7s$ from the large cluster, retain the coordinates with valuation bound at least $h$. Their binary digit at $h$ is the known trace when equality holds, and zero otherwise. On these coordinates allow the six rational logarithm planes, and every padding moment column whose bound is at most $h$. If the reduced columns are independent they span a saturated lattice. In particular, any linear combination over $\mathbb Q_2$ that is divisible by $2^h$ in all retained coordinates has its digit at $h$ in this binary span. This remains valid modulo terms of valuation greater than $h$, by completing the columns to an integral basis. A dependent system supplies no test at that level. Intersect the resulting requirements on $\bar u$ over the tested levels. The verifier excludes all 2047 units for each orbit and each standard padding disk.

For $m\le3$, moments with $l>16m$ have valuation greater than $7s$. Indeed the roots have valuation at least $s/m$ by their monic equation, and $l/m-\log_2 l>7$ for $l>16m$, as follows from monotonicity in this range. For the other moments $l,k\le48$. The computed bounds are minima of affine functions $ks+e-v_2(k)$ with $0\le e\le k$. Each retained cusp coefficient adds at most five to the intercept, since only binomial indices zero, one or two occur and $1\le b\le21$. All slopes in the comparisons are integers and all intercepts lie between $-5$ and $53$. Thus the orderings at $s=65$ persist for every larger integer $s$. The finite test covers depths one through 65. For the nonstandard cubic padding places in degree fourteen, the first Picard offset alone lies outside the span even after admitting all eleven tangent digits of the large cluster.

| Degree | Standard, linear test | Standard, quadratic test | Excluded modulo 4 | Excluded modulo 8 | Excluded modulo 16 | Large cusp disks excluded | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| 13 | 305 | 3 | 14417 | 350 | 6 | 42 | 15123 |
| 14 | 363 | 9 | 29025 | 566 | 14 | 90 | 30067 |

The final cusp column counts six choices of the large orbit and respectively seven or fifteen degree-two or degree-three residue divisors for the padding. The total in each row agrees independently with the zeta count above.

## Degrees fifteen through seventeen and the exact minimum

For the rational cusp disks with the missing thirteenth jet, the same second-order obstruction above works with multiplicities through seventeen and with standard padding. The verifier checks linear independence of every other first-order coefficient on the whole divisor and separates the two obstruction vectors on each disk.

For a large nonrational cusp with four, five or six points of standard padding, the absolute values of the leading padding moments need sharper control. For a monomial with multiplicities $r_j$ in $-\log(1+\sum c_jT^j)$ write $k=\sum r_j$ and $l=\sum j r_j$. The absolute coefficient is $(k-1)!/\prod r_j!$. Its binary valuation is
$$
 \sum_j \operatorname{popcount}(r_j)-\operatorname{popcount}(k-1)-1.
$$
Consequently a known lower bound for each $v_2(c_j)$ gives a lower bound for the nonlinear part of $M_l$ by taking the minimum over these monomials of length at least two. All terms with $k\ge9$ have valuation greater than $7s$: the coefficient also has valuation at least $-v_2(k)$ by the multinomial theorem and $ks-v_2(k)>7s$ for $k\ge9$, $s\ge1$. Thus only $k\le8$ and $l\le8m$ matter to the tests.

At a test level $h\le7s$, retain the large-cusp coordinates as above, and form the matrix whose columns are the six logarithm planes and the admissible padding moments. The reduced columns must be independent to use a test. The rank check gives an integral left inverse on a square minor. Reducing the resulting coefficients at depth $h$ gives two conclusions simultaneously. First the digit of the large cusp must lie in the binary span. Second, each surviving unit digit determines the unique digits of the unknown coefficients at that level. The code computes these coordinates by Gaussian elimination, keeping the unit candidates as bit sets. For a padding moment whose coefficient column has required no division by two, this bounds $v_2(M_l)$ below by $h$, or by $h+1$ when its digit vanishes for every surviving unit. At the quadratic padding place both integral basis components must vanish. For $l\le m$, the linear term of $M_l$ is $-c_l$, so the minimum of the new moment bound and the bound for its nonlinear part is a lower bound for $v_2(c_l)$. These improvements can be applied at the next level. Omitted terms of valuation greater than $h$ do not affect either conclusion. [Moment and digit calculations](refined_moments.py) · [Integral minor identity in Lean](MomentMinor.lean)

Test $s=1,\ldots,11$ individually. A single further calculation works on the entire interval $s=12+t$, $t\ge0$. In that calculation a pair $(a,b)$ certifies valuation at least $a+bt$. Adding bounds adds their two components. Taking the componentwise minimum gives a valid lower bound on a sum; a proposed improvement replaces an old bound only if both components dominate. A column may be omitted above level $(h_0,h_1)$ if $a>h_0$ and $b\ge h_1$. The verifier keeps a large-cusp coordinate only if its valuation bound is identically the test level or is strictly greater for every $t$. Thus the equalities used for the trace digit hold on the entire interval. This verifies all positive integer depths without an extrapolation from a sample of larger depths.

For nonstandard padding use the first Picard offset of the padding and admit the eleven tangent digits at the large cusp. Only the doubled cubic padding in degree seventeen survives. Its six padding columns are independent modulo the first plane and the large cusp tangent columns, so all six elementary digits vanish. The doubled reference offset is then known in the second kernel from the Cartier calculation. Test its digit at depth two, where the padding contributes its six linear columns. Retain the coordinates of the large cusp whose valuation bound is at least two. The deep planes have full binary rank on these rows. For $s=1$ impose the first-kernel condition as well. For $s=2$ only weight one contributes at level two, and for $s\ge3$ the large cusp contributes zero there. The affine systems exclude both cubic places in both Frobenius orbits.

| Degree | Standard, linear test | Standard, quadratic test | Excluded modulo 4 | Excluded modulo 8 | Excluded modulo 16 | Large cusp disks excluded | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| 15 | 423 | 21 | 58433 | 866 | 26 | 186 | 59955 |
| 16 | 486 | 39 | 117441 | 1340 | 47 | 378 | 119731 |
| 17 | 549 | 66 | 235841 | 1988 | 77 | 762 | 239283 |

The full degree-seventeen census therefore leaves only divisors supported on the three rational cusps and the standard quadratic point. Padding with a rational cusp gives the same conclusion in all lower degrees.

For a separate certificate attaining the upper bound, put
$$
 R(T)=\frac{(1+T)^{23}-T^{23}-1}{23T(1+T)(1+T+T^2)} .
$$
This is a monic integral polynomial of degree eighteen. All irreducible factors of its reduction have degree six at $q=3$ and degree nine at $q=23$. The verifier checks $T^{q^d}=T\pmod R$ for these pairs $(q,d)$ and also $\gcd(R,T^{q^{d/\ell}}-T)=1$ for each prime $\ell\mid d$. Any monic rational factor must therefore have degree divisible by both six and nine. Thus $R$ is irreducible over $\mathbb Q$. Any root supplies the point $(T:1:-1-T)$ with exact field degree eighteen. Its coordinate ratios cannot both be roots of unity, since $|T|=|1+T|=1$ would give $T^2+T+1=0$. This proves $D(23)=18$ in the computer-assisted argument.

## Reproduction

With the pinned dependencies from [exponent 19](../nineteen/README.md), run the following in this directory.

```sh
../nineteen/.venv/bin/python rank_sieve.py
```

The earlier independent degree-two and degree-three checks remain in `quadratic.py` and `cubic.py`. From the pinned `thirteen/lean` environment, run `lake env lean ../../twentythree/QuinticSection.lean`, `lake env lean ../../twentythree/ThreeCusps.lean`, and `lake env lean ../../twentythree/MomentMinor.lean`. The rank and completeness arguments above combine the algebra, the Python/FLINT computation, and the cited arithmetic results.
