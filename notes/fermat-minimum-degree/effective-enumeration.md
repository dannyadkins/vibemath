# Effective enumeration through degree p−2 at every prime exponent

**Conditional theorem (proof draft).** Assume the fixed-relative-degree number-field $abc$ inequality supplied in the question, only over the base field $\mathbb Q$ and only at the single slope $11/10$. For each prime $p\ge11$ the following explicit procedure lists **every** closed point on $X^p+Y^p=Z^p$ of degree at most $p-2$. It needs no rank, class-number or conjectural all-fields slope estimate. The bound is impractically large. It gives a terminating test at each exponent and does not evaluate the outstanding minima.

Put
$$
 C_p=2^{\,2^{((p+1)!)^{160}\,121}},\qquad
 H_p=10(C_p+18p^3+1),\qquad H'_p=4p(H_p+p^2+1).
$$
Every such point has projective log height at most $H'_p$. Apart from points on rational lines having degree above $(p-1)/2$, the stronger bound $H_p$ suffices. Debarre and Klassen proved qualitative finiteness in this full degree range for smooth plane curves of degree at least seven. Their result also explains why raising the degree ceiling by one changes the question. [Debarre and Klassen, Theorems 1–2](https://arxiv.org/abs/alg-geom/9210004)

## Generators and interpolation on a Galois orbit

Use $x^p+y^p=1$ in the torus, $K=\mathbb Q(x,y)$, $d=[K:\mathbb Q]\le p-2$, $\eta=h([1:x:y])$, and $\Delta=\log|\operatorname{Disc}K|/d$. Both $x$ and $x^p$ separately generate $K$, and so do $y$ and $y^p$. In fact if $L\subseteq K$, $a\in K^\times$ and $a^p\in L$, take $m=[K:L]<p$ and apply the norm: $N(a)^p=(a^p)^m$. Bézout for $p,m$ gives a $p$th root of $a^p$ in $L$. The quotient with $a$ is in $\mu_p(K)=\{1\}$, since $d<p-1$. Apply this to both coordinates over $\mathbb Q(x^p)=\mathbb Q(y^p)$.

Let $J=(p-3)/2$. If the geometric orbit is noncollinear, monomials in $x,y$ of total degree at most $\lfloor d/2\rfloor$ span $K$. To prove this, every line contains at most $(d+1)/2$ orbit points. Otherwise it is the unique line containing that many (two lines have at most one common point), so it is rational. Transitivity would put the whole orbit on it. Fix an orbit point $P$ and group the other points by their lines to $P$. With $k=\lfloor d/2\rfloor$, every group has size at most $k$. If necessary pad with a single dummy to give $2k$ entries, with each group kept contiguous. Pair entry $i$ with entry $i+k$, $1\le i\le k$. Genuine pairs belong to different groups. Each joining line therefore misses $P$, and a singleton can be covered with a line missing $P$. The product of the at most $k$ lines separates $P$ from the rest. Evaluation over a splitting field is surjective by these separators. The rational evaluation matrix has the same rank after base extension, using the splitting of $K\otimes\overline{\mathbb Q}$. For $d\le p-2$, $k\le J$. If the orbit is collinear but $d\le(p-1)/2$, the powers of $x$ through $d-1\le J$ already span.

## A strict gain in the discriminant estimate

Let $N=(J+1)(J+2)/2=(p^2-1)/8$. In either spanning case above the integer relations on all $N$ monomials form a primitive lattice $\Lambda\subset\mathbb Z^N$ of rank $m=N-d$. For any nonzero coefficient vector $a\in\Lambda$, let $F$ denote its polynomial. The integer resultant
$$
 R(T)=\operatorname{Res}_Y(T^p+Y^p-1,F(T,Y))
$$
is nonzero. The Fermat polynomial is geometrically irreducible and $0\ne F$ has total degree below $p$. The polynomial $R$ vanishes at $x$. Its coefficient sum is bounded by $(p+J)!\,3^J(\sqrt N\,\|a\|_2)^p$ by the Sylvester determinant, including when $F$ is independent of $Y$. The primitive minimal polynomial of $x$ divides $R$. Its log Mahler measure is $d h(x)$, so $d h(x)\le\log\|R\|_1$. At finite places $|y|\le\max(1,|x|)$, and the archimedean inequality has the additional factor $2^{1/p}$. Thus
$$
 \log\|a\|_2\ge(d/p)\eta-6p .
$$
Here $\log((p+J)!)\le 2p\log(2p)$, $J\le p/2$, $d<p$ and $\sqrt N\le p$ suffice. Minkowski's convex body theorem on a cube in the Euclidean span of $\Lambda$ gives a nonzero vector of norm at most $\sqrt m\,\operatorname{covol}(\Lambda)^{1/m}$. In particular $\log\operatorname{covol}(\Lambda)\ge m(d\eta/p-7p)$.

For clarity, the determinant comparison with the **field** discriminant is
$$
 \Delta\le 2J\eta+\log N-\frac2d\log\operatorname{covol}(\Lambda).
$$
Evaluate all the monomials at all $d$ embeddings. For the resulting $d$ by $N$ complex matrix $M$, its Euclidean row volume $\det(MM^*)^{1/2}$ equals the kernel covolume times the absolute embedding determinant of a basis of the image lattice. Indeed a basis of the primitive integral kernel extends to a unimodular basis; equivalently the complementary maximal minors give the same identity by Cauchy–Binet. The image lattice lies in $\mathfrak a^J$ for $\mathfrak a=(1,x,y)\mathcal O_K$, so its absolute embedding determinant is at least $|\operatorname{Disc}K|^{1/2}N(\mathfrak a)^J$. The row lengths are at most $\sqrt N\,\max(1,|\sigma x|,|\sigma y|)^J$. Combining the finite and infinite factors gives the claimed inequality. In particular,
$$
 \Delta\le (p-3-2m/p)\eta+16p^3 .                                      \tag{1}
$$
This uses $m\le N<p^2$ and $d\ge1$. The gain $2m/p$ is essential at the two largest degrees.

## The fixed-degree height input

The normalized radical of $x^p$ is at most $3\eta$. At a finite place set $v_0=\min(0,v(x),v(y))$. A place in the radical contributes one, which is at most $(0-v_0)+(v(x)-v_0)+(v(y)-v_0)$. For each of the three coordinates the normalized sum of its finite contributions is bounded by $\eta$, by scaling the projective point by that coordinate and using nonnegativity of the infinite contributions. This proves the radical bound, including simultaneous poles.

Take base field $\mathbb Q$, relative degree $d$, parameter $9$ in the supplied inequality. The error over this base is $C_{d,9}=2^{\,2^{((d+3)!)^{160}\,121}}\le C_p$. The inequality and (1) give
$$
 p\eta\le \tfrac{11}{10}(p-2m/p)\eta+
               \tfrac{11}{10}\,16p^3+C_{d,9}+\log 2 .
$$
For $p\ge11$, $8m\ge(p-3)(p-5)$ and $22m\ge p^2+p$: the last inequality follows by expanding $2(p-11)(7p-15)\ge0$. Hence $p-\frac{11}{10}(p-2m/p)\ge1/10$. This proves $\eta\le H_p$. [Lean specialization of the fixed-degree hypothesis and numerical margin](FiniteEnumeration.lean) · [Supplied arithmetic statement as copied into the repository](../uniform-fermat/lean/UniformFermat/Input.lean)

## Larger orbits on rational lines

For $d>(p-1)/2$ on a rational line, first consider the distinguished line $x+y=1$, whose coefficients have height zero. On any other rational line the residual intersection has degree $p-d$ between two and $(p-1)/2$. The three rational Fermat points are the cusps by Fermat's Last Theorem. They are collinear, and a rational line different from that line contains at most one. At a cusp the intersection is simple unless the line is the cusp tangent, which spends all $p$ degrees there. Nonrational cusps have degree $p-1$. Thus the complementary divisor contains a torus closed point of degree between two and $(p-1)/2$. It has height at most $H_p$ by the preceding argument. Two conjugates give the line by cross product, so its primitive integral coefficient maximum is at most $2\exp(2H_p)$. The same bound covers the distinguished line. Apply the resultant bound again with $J=1$ and coefficient sum at most $6\exp(2H_p)$ to get $\eta\le H'_p$. The cusps of degree at most $p-2$ are already known. This completes the uniform height bound in all cases.

## Replaying a coefficient box

For $d\le p-2$ enumerate primitive irreducible polynomials $f\in\mathbb Z[X]$ of degree $d$, positive leading coefficient and nonzero constant. A bound $H$ for $\eta$ bounds every coefficient of both coordinate polynomials by $2^d\exp(dH)$. For example $2^{d(2H'_p+1)}$ is a sufficient integer box. For an input with leading coefficient $a$ and roots $\xi_i$, put
$$
 Q_f(T)=a^p\prod_i(T-\xi_i^p).
$$
This is the primitive minimal polynomial of $\xi^p$. Its degree is $d$ by the norm argument. Its leading coefficient is $a^p$: the univariate height formula and $h(\xi^p)=p h(\xi)$ identify the primitive leading coefficient after cancellation of the archimedean terms. Its constant is $f(0)^p$ since $p$ is odd. Two polynomials $f,g$ in the box are the ordered coordinate polynomials of a torus point exactly when $Q_g(T)=(-1)^d Q_f(1-T)$. Indeed a root of $Q_f$ and its complement define the same field, and each has its required $p$th root in that field. The root there is unique. Thus the match describes one rational closed point, including when $f=g$. For $Z=1$ torsion is decided by testing both coordinate minimal polynomials for cyclotomicity. Adjoin the rational cusps if listing the projective points.

The [enumerator](enumerate_coordinates.py) computes $Q_f$ and the inverse expression for $\xi$ by linear algebra in $\mathbb Q[X]/(f)$. It first checks whether $(-1)^d\operatorname{Res}(f,1-X^p)$ is a possible partner's constant raised to $p$. This test applies even to nonmonic inputs. Every reported match includes the explicit second coordinate as a polynomial in the first, and the verifier substitutes it into both equations.

    python enumerate_coordinates.py --prime 29 --max-degree 7 --height 2

Here height in the command means the **integer coefficient maximum of both primitive polynomials**, not logarithmic height. In this box the only ordered closed point is the standard quadratic pair. As a separate check the program reconstructs the actual distinguished-line orbits at $p=11,13,17,19,23,29$, including the degree-24 orbit at 29. These replays do not cover the theoretical box. Even combined with the [conditional large-exponent cutoff](conic-exclusion/critical-cutoff.md), the finite reduction has not decided whether any prime violates the predicted formula.

## Degree p−1 outside the three cusp pencils

There is an effective description of the next degree for every prime $p\ge11$. All collinear degree-$p-1$ orbits are residual intersections on rational lines through one of the three rational cusps. For **every other** degree-$p-1$ orbit the [plane-curve determinant](plane-curve-enumeration.md#upper-bound-for-the-field-discriminant) gives a computable height ceiling. A single fixed-degree $abc$ slope $1001/1000$ works for all these primes. Indeed the Belyi map $x\mapsto x^p$ has $k=p,e=3$ in that argument. For $p\ge13$ its discriminant coefficient is $b=p-3-(p-1)(p-11)/(4p)$. The gap before the slope error is at least $(p-11)/5>p/1000$, and $3+b<p$. For $p=11$ the two-relation improvement gives $b=8-1/55$ and $11/1000<1/55$. The general enumeration routine in the proof uses a separating linear projection, so it also treats fields containing $\mu_p$. The specialized coordinate-matching script above is for $d\le p-2$ only.

To check the Lean files from the pinned project in [uniform-fermat/lean](../uniform-fermat/lean), run the following with its declared mathlib revision.

    lake build UniformFermat.Radical
    lake env lean ../../fermat-minimum-degree/FiniteEnumeration.lean
    lake env lean ../../fermat-minimum-degree/conic-exclusion/PlaneBezoutian.lean
