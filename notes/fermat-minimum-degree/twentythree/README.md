# Quadratic and cubic points at Fermat exponent 23

The only points of exact degree two on $F_{23}:X^{23}+Y^{23}+Z^{23}=0$ are the pair $T_0$ consisting of $(\omega:\omega^2:1)$ and its conjugate, where $\omega^2+\omega+1=0$. There are no points of exact degree three. This gives the bounds $4\le D(23)\le18$. It uses the published rank bound for one quotient and a finite computation. The proof awaits independent review.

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

## Reproduction

In this directory, using the environment and pinned dependencies from [exponent 19](../nineteen/README.md), run

```sh
../nineteen/.venv/bin/python quadratic.py
../nineteen/.venv/bin/python cubic.py
```

The scripts reconstruct the sections and all finite tests using Python and FLINT. From the pinned `thirteen/lean` environment, run `lake env lean ../../twentythree/ThreeCusps.lean` for the determinant argument. The curve, its logarithms and the completeness of the disk analysis are treated in the manuscript argument above.
