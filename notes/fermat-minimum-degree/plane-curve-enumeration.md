# Effective low-degree points on smooth plane curves

**Conditional theorem (proof draft).** Assume the supplied fixed-relative-degree $abc$ inequality over $\mathbb Q$, with its stated computable constants. Given an equation of a smooth geometrically integral plane curve $C/\mathbb Q$ of degree $n\ge7$, there is an algorithm to list **all closed points of degree at most $n-2$**, allowing the field of the point to vary. For $n\ge10$ there is also an algorithm to list all degree-$n-1$ points whose conjugates are noncollinear. Every remaining point of degree $n-1$ is the residual intersection with a rational line through a rational point. For prime-degree Fermat curves $p\ge11$ these lines run through the three rational cusps. The algorithm describes the exceptions by a finite height search. It does not assert that the list of exceptions is empty.

Debarre and Klassen proved the qualitative finiteness statement for $n\ge7$ and the rational-line description up to finitely many exceptions for $n\ge8$. Here the contribution is a way to compute a height ceiling from the plane equation and the assumed arithmetic inequality. The degree-$n-1$ assertion here leaves the octic and nonic endpoints open. The Belyi reduction of bounded-degree height inequalities to $abc$ is classical. The determinant estimate below supplies a strict gain against the field discriminant. [Debarre and Klassen](https://arxiv.org/abs/alg-geom/9210004) · [Mochizuki, Theorem 2.1](https://www.math.okayama-u.ac.jp/mjou/mjou52/_01_mochizuki.pdf) · [Fermat specialization with numerical constants](effective-enumeration.md)

## Arithmetic input from a single plane equation

Write $\eta=h(P)$ for the absolute projective logarithmic height, $d=[K:\mathbb Q]$ for $K=\mathbb Q(P)$, and $\Delta=\log|\operatorname{Disc}K|/d$. Fix a rational linear projection $g:C\to\mathbb P^1$ from a point off $C$. By Belyi's construction there is a rational polynomial $\beta$ of degree $k$ taking the finite branch values of $g$ into $\{0,1\}$ and having all its finite critical values there. One can obtain it by enumerating rational polynomials and testing these two finite sets by elimination. Thus $f=\beta\circ g=[A:B]$ is branched only over $0,1,\infty$ and $A,B$ are integral homogeneous forms of degree $k$ with no common zero on $C$. [Belyi's polynomial construction](https://verso.mat.uam.es/~gabino.gonzalez/Girondo_Gonzalez-Diez.pdf)

Let $E$ be the **reduced** inverse image of those three values. Riemann–Hurwitz gives $K_C\sim f^*\mathcal O(1)-E$, since the ramification divisor is the full inverse image of the three values minus its reduction. Adjunction gives $K_C\sim(n-3)H$, with $H$ a line section. Consequently $E\sim eH$, $e=k-n+3$. The equivalences hold over $\mathbb Q$. There is an integral homogeneous form $S$ of degree $e$ cutting out precisely $E$ on $C$. Restriction of forms is surjective by $H^1(\mathbb P^2,\mathcal O(e-n))=0$. Compute $S$ by linear algebra through the reduced fiber points, discarding forms that vanish identically on $C$. The degree $ne$ then ensures that every zero on $C$ is simple.

Outside this computable finite divisor,
$$
 h(f(P))\ge k\eta-c_1,\qquad
 r_K(f(P))\le e\eta+c_2.                                                    \tag{1}
$$
Both constants can be obtained with rational polynomial arithmetic. Since $C,A,B$ have no common projective zero, find homogeneous identities $b X_i^M=U_i C+V_i A+W_i B$ with $b$ a nonzero integer, for all three coordinates. Termwise estimates in the identities give the lower height comparison with, for instance, $c_1=\log\max_i(1,\|V_i\|_1+\|W_i\|_1)+\log(2|b|)$ after clearing denominators. Here and below $C$ in a polynomial identity means its primitive integral equation. Since $S$ vanishes on $C=A B(A-B)=0$, likewise compute $b' S^a=U C+V A B(A-B)$ with integral coefficients. At a good prime $q\nmid bb'$ choose locally primitive projective coordinates. Reduction of $f(P)$ to $0,1,\infty$ forces positive valuation of $S$ in these coordinates. The normalized sum of the positive valuations of $S$ on primitive coordinates is bounded by $e\eta+\log\|S\|_1$ by the product formula. All places over the bad primes cost at most $\sum_{q\mid bb'}\log q$. This gives $c_2$, independently of the point field. Absolute values at the infinite places use the usual local degree weights.

For a slope $1+\delta$, $\delta=1/(t+1)$, the supplied inequality now gives
$$
 (n-3-\delta e)\eta\le(1+\delta)\Delta+C_{d,t}+c_1+(1+\delta)c_2 .         \tag{2}
$$
There are only finitely many $d$ under consideration. The parameter $t$ can be increased after computing the projection and the discriminant coefficient below.

## Upper bound for the field discriminant

Handle the chosen line at infinity separately by factoring its intersection with $C$. In the affine chart write $P=(x,y)$ and allow the shears $x'=x+a y$, $y'=y$, for integers $0\le a\le n+\binom d2$. At most $n$ choices put the projection center on $C$ and at most $\binom d2$ fail to separate geometric conjugates. At least one choice therefore has $\mathbb Q(x')=K$ and gives $h(x')\ge\eta-c_3$ with computable $c_3$ independent of $P$. Indeed $[x':1]$ is projection from a point off $C$ and the basepoint-free lower comparison used for (1) applies with linear forms. The height in the sheared plane coordinates differs from $\eta$ by at most $\log(1+|a|)$. Use the worst constant over the finite set of allowed projection centers.

Write $J$ for the interpolation degree, $N=(J+1)(J+2)/2$, and $m=N-d$. Suppose degree-$J$ monomials span $K$ over $\mathbb Q$, $J<n$ and $m>0$. The [embedding determinant calculation](effective-enumeration.md#a-strict-gain-in-the-discriminant-estimate) gives
$$
 \Delta\le 2J\eta-\frac2d\log\operatorname{covol}(\Lambda)+O_{C,n}(1)
$$
for the rank-$m$ primitive integral lattice $\Lambda$ of relations among these monomials. All errors in this section are computable. For any nonzero relation $F$ take the resultant in $y'$ with the transformed equation of $C$. It is nonzero by irreducibility and $J<n$, and its Mahler measure is at least $\exp(dh(x'))$ by the minimal polynomial. Its coefficient sum is at most $(n+J)!\,\|C_a\|_1^J(\sqrt N\|F\|_2)^n$, with $C_a$ the integral transformed equation. Thus each successive minimum $\lambda_i$ of $\Lambda$ satisfies $\log\lambda_i\ge(d/n)\eta-O_{C,n}(1)$. Minkowski's second theorem gives $\log\operatorname{covol}(\Lambda)\ge\sum_i\log\lambda_i-(m/2)\log m$, using the cube inside the Euclidean unit ball. We obtain
$$
                 \Delta\le (2J-2m/n)\eta+O_{C,n}(1).                       \tag{3}
$$

**Extra gain when $d=2J$ and the orbit is noncollinear.** No line contains more than $J$ points of the orbit. Two distinct lines with $J+1$ points would have union of size at least $2J+1$, and a unique such line would be rational and contain the whole orbit. At any geometric point $Q$ outside the orbit, group the $2J$ orbit points by lines to $Q$. Every group has size at most $J$. Order groups contiguously and pair entry $i$ with entry $i+J$ for $1\le i\le J$. The product of the $J$ joining lines vanishes on the orbit and misses $Q$. Thus the rational space of degree-$J$ vanishing forms, after scalar extension, has base locus contained in the orbit. In particular its forms have no common component.

Choose $m$ linearly independent integral relations of Euclidean norm at most $\lambda_m$. Their span is the entire vanishing space after dehomogenization. Fix the first form $F$ and take $G=\sum_{i=1}^m b^{i-1}F_i$. For each geometric irreducible factor of $F$, at most $m-1$ scalar values $b$ make $G$ divisible by it, as follows by passing to the quotient by that factor. Hence a nonnegative integer $b\le J(m-1)$ gives coprime $F,G$. Their nonzero resultant vanishes at $x'$ and has coefficient sum at most $(2J)!(\sqrt N\,m(1+Jm)^m\lambda_m)^{2J}$. In the applications $J<d$ and $x'$ generates $K$, so neither form can be a nonzero polynomial in $x'$ alone. This improves the last minimum to $\log\lambda_m\ge(d/(2J))\eta-O_{C,n}(1)$. Substituting in the determinant gives
$$
               \Delta\le \left(2J-\frac{2(m-1)}n-\frac1J\right)\eta
                          +O_{C,n}(1).                                      \tag{4}
$$
The estimates exhibit how to compute each constant by finite maxima, coefficient sums and factorials. They do not require an equation of the orbit as part of the input to the algorithm.

## Strict inequalities and enumeration

For $d\le n-2$ put $J=\lfloor(n-2)/2\rfloor$. A noncollinear orbit admits degree-$\lfloor d/2\rfloor$ separators by pairing the other points as in the [Fermat proof](effective-enumeration.md#generators-and-interpolation-on-a-galois-orbit), hence it has full evaluation rank. For a collinear orbit with $d\le J+1$, powers of $x'$ already give full rank.

* For odd $n\ge7$, $2J=n-3$ and $m\ge(n-3)(n-5)/8>0$. Formula (3) gives a coefficient strictly below $n-3$.
* For even $n\ge8$, the worst coefficient in (3) is at $d=n-2$. Its gap below $n-3$ is $(n-2)(n-8)/(4n)$. It is positive except when $n=8,d=6$. There $J=3,m=4$, and (4) gives $5-1/12$ for a noncollinear orbit. Collinear orbits of this degree are handled below.

For a noncollinear orbit of degree $d=n-1$, take $J=\lfloor(n-1)/2\rfloor$. For even $n\ge10$ the gap in (3) is $(n^2-10n+8)/(4n)>0$. For odd $n\ge11$ it is $(n-1)(n-11)/(4n)$. At $n=11,d=10$ formula (4) gives $8-1/55$. This treats the boundary for every $n\ge10$.

Write the applicable upper bound as $\Delta\le b_C\eta+c_4$ with $b_C<n-3$. Choose $t$ so large that $\gamma=n-3-b_C-\delta(e+b_C)>0$. Equations (2) and (3) or (4) give the computable height ceiling
$$
       \eta \le [C_{d,t}+c_1+(1+\delta)(c_2+c_4)]/\gamma.
$$
Ceilings may be rounded upwards by rational interval bounds. Enumerate the primitive minimal polynomials of both affine coordinates in the resulting coefficient boxes. Factor each candidate second polynomial over the field generated by a root of the first, retaining roots in extensions giving total degree $d$. Evaluate the plane equation, compute the actual coordinate field and identify conjugate pairs. This procedure also covers coordinates that do not individually generate $K$. The exceptional Belyi fibers and the line at infinity are finite explicit intersections to be adjoined separately.

Finally, if $J+1<d\le n-2$ and the orbit is collinear, its unique line is rational. The residual divisor has degree between two and $J+1$. All its closed points have already been listed. Two distinct geometric points determine the line. If supported at one geometric point, the residual divisor has multiplicity at least two and the line is the tangent there by smoothness. Iterate over these finitely many secants and tangents, factor the intersections and retain the prescribed degrees. When $d=n-1$ the residual divisor instead has degree one, giving precisely the rational-point pencil description claimed above.

There is also a finite, computable list of reducible or nonreduced fibers for projection from **any rational point** on these curves, including $n=7,8,9$. For each rational point $Q$, include its tangent line. On any other line through $Q$ the residual divisor has degree $n-1$ and omits $Q$. If that divisor splits or repeats a constituent, some constituent has degree at most $\lfloor(n-1)/2\rfloor$. Its geometric points are in the preceding finite list. Form the lines through $Q$ and those points, test rationality of the line and factor the residual divisor. This enumerates every exceptional line in each pencil and determines the factor degrees. At the Fermat exponents through 59 there is already a separate [classification of all rational line sections](line-irreducibility/fixed-primes.md) under the arithmetic hypotheses there.

[Lean checks for the two endpoint coefficients](FiniteEnumeration.lean) · [Exact octic example of the extra relation](check_octic_endpoint.gp)

## Two concrete octics

On $Y^8=X^8+X^4Z^4+Z^8$ the polynomial on the right has eight distinct projective roots. The affine map $f=(X/Z)^{12}$ has all branch values over $0,1,\infty$, since $x^{12}-1=(x^4-1)(x^8+x^4+1)$. The degree-seven reduced fiber form is $S=XZY(X^4-Z^4)$. Its 56 geometric zeros comprise eight points over $X=0$, eight over $Z=0$, eight over $Y=0$, and 32 over $X^4=Z^4$. At every finite place $|y|\le\max(1,|x|)$ and at every infinite place the extra factor is at most $3^{1/8}$. The product factorization works in every residue characteristic. Thus in (1) one may use $c_1=(3/2)\log 3$ and $c_2=\log 2$. For a degree-six noncollinear point the discriminant coefficient is $59/12$. Already $\delta=1/200$ gives a positive margin $5-59/12-(7+59/12)/200=19/800$ in (2). This illustrates the arithmetic step on a nondiagonal curve.

The second example tests the endpoint geometry itself. On the smooth projective closure of
$$
 x^8-4x^4-2x^2+y^8+y^3=2
$$
take $(x,y)=(t,t^2)$ with $t^6=2$. Its sextic orbit is noncollinear. Its spaces of evaluated forms in degrees $0,1,2,3$ have ranks $1,3,5,6$. The four-dimensional kernel in degree three is spanned by $y-x^2,\ x(y-x^2),\ y(y-x^2),\ y^3-2$. The resultant of the first and last is $x^6-2$. Smoothness follows because the critical values of $x^8-4x^4-2x^2$ and $2-(y^8+y^3)$ are disjoint, and the eight points at infinity are simple. The [PARI/GP check](check_octic_endpoint.gp) verifies these assertions exactly.
