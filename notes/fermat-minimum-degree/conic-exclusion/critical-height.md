# Heights of Fermat intersections and their critical points

Let $f(X,Y)\in\mathbb Z[X,Y]$ be primitive, geometrically reduced, of total degree $e$, with coefficient maximum $H$. On every geometric component assume that $X$, $Y$ and $X/Y$ are nonconstant. Write $m(f)$ for its logarithmic Mahler measure. All constants below depend only on $e$. The coefficients of $f$ may vary with the exponent.

**Height theorem (unconditional proof draft).** For primes $p$ sufficiently large in terms of $e$, let $\mathcal P$ be the set of distinct geometric affine intersections of $f=0$ with $x^p+y^p=1$. Put $n=p-1$. On $f=0$ write $t=x/y$, $r=f_x/f_y$, $U=t^n/r$. Let $\mathcal C$ be the geometric points with $U=1$ at which $x,y,f_x,f_y,xf_x+yf_y$ are nonzero and $U-1$ has a simple zero. Then
$$
\begin{aligned}
\sum_{P\in\mathcal P}h([1:x_P:y_P])&=p\,m(f)+O_e(\log(2pH)),\\
\sum_{Q\in\mathcal C}h(y_Q)&=(p-1)m(f)+O_e(\log(2pH)).
\end{aligned}
$$
Here $h$ is absolute logarithmic height. A closed point contributes once per embedding. The first estimate also holds with intersection multiplicities. Points with root-of-unity coordinates and all Fermat points on the coordinate axes contribute zero height. The first formula strengthens the one-sided arithmetic Bézout estimate for these sections. The second supplies the critical-height estimate in the minimum-degree argument without invoking an arithmetic conjecture.

## Two resultants and a differential estimate

Use $Y$ as base variable, write $d=\deg_X f$, $a=\operatorname{lc}_X f$, and let $x_1,\ldots,x_d$ be its roots over $\overline{\mathbb Q(Y)}$. There is no horizontal component, so its $X$-coefficient polynomials have no common complex zero. Its discriminant in $X$ is nonzero. Differentiation along a branch has $Y'=1$ and $x'=-f_y/f_x$. The two choices of the second polynomial $h$ and of its summands $h_i$ are

| Section | $h=\sum_i h_i$ | $N$ |
|---|---|---:|
| Fermat | $X^p+Y^p-1$ | $p$ |
| Critical | $X^n f_y-Y^n f_x$ | $n$ |

Set $R(Y)=\operatorname{Res}_X(f,h)=a^{D}\prod_j h(x_j,Y)$ with $D=\deg_X h=N+O_e(1)$. In each case $\deg R=O_e(N)$ by the two resultant degree bounds. Write $s$ for the number of summands. The column of $h,h',\ldots,h^{(s-1)}$ on a branch is the matrix $A=(h_i^{(j)}/h_i)_{0\le j<s,\,1\le i\le s}$ times the column of the summands. Its entries are rational functions in $x,Y$ of bounded degree, with rational expressions having integral coefficients of size $(2NH)^{O_e(1)}$. This follows by logarithmic differentiation at most twice. The large powers disappear.

The matrix is generically invertible on every component. For the critical section, $t^n/r$ is nonconstant once $n>e(e-1)$, since $t$ is nonconstant and $\deg r\le e(e-1)$ on the normalization by Bézout. For the Fermat section a zero determinant would make $(x^p)'/(Y^p)'$ constant, and then $x^p=cY^p+b$ for constants $b,c$ on that component. If $bc=0$, one of the assumed nonconstant functions would be constant. Otherwise this is a smooth irreducible plane curve of degree $p>e$. The contradiction also shows that $R$ is nonzero. The entries of $A^{-1}$ have rational expressions of the same bounded complexity.

We use finitely many nonzero control polynomials in $\mathbb Z[Y]$. Their count and degrees are $O_e(1)$ and their coefficient sizes are $(2NH)^{O_e(1)}$. Include $Y$, $a$, and the discriminant $\Delta$ of the integral monic polynomial $a^{d-1}f(T/a,Y)$ in $T$. On a branch, the functions $x,Y,f_x,f_y,xf_x+yf_y,\det A$ and their reciprocals, and the entries of $A^{-1}$, have upper bounds from such polynomials: for a rational expression $z=B/C$, take the leading coefficient in $T$ of $\operatorname{Res}_X(f,CT-B)$. Its leading coefficient is nonzero since $C$ vanishes identically on no component. The resultant is a polynomial relation for $z$ with the indicated bounds, using the fixed-size determinant. For reciprocals this requires a generically nonzero function. For the radial derivative, identically $xf_x+yf_y=0$ would give $(x/Y)'=0$. For entries that vanish, only an upper bound is used. All denominators can be chosen products of the listed generically nonzero factors and the denominator and numerator of $\det A$.

## Finite primes and the content of the resultant

Fix a rational prime $q$. Complete $\mathbb Q(Y)$ at the Gauss norm extending $|q|=q^{-1}$ and satisfying $|Y|=1$. Its integers form a discrete valuation ring with uniformizer $q$. Differentiation in $Y$ is norm-nonincreasing there, by the polynomial derivative and quotient rule and passage to the completion.

In a root field of $f$ over this completion,
$$
                         |z'|\le |\Delta|^{-3}|z|.                         \tag{1}
$$
Here and throughout this subsection the norm on a polynomial of $Y$ is the Gauss norm. To verify (1), put $\theta=ax$ and let $P$ be its integral monic polynomial of degree $d$ above. All its roots are integral. The product formula for the polynomial discriminant gives $|P'(\theta)|\ge|\Delta|$, so implicit differentiation gives $|\theta'|\le|\Delta|^{-1}$. For integral $z$ in the root field, $\Delta z$ is an integral-coefficient polynomial in $\theta$: use the trace equations on the power basis for the local minimal polynomial. Its discriminant divides $\Delta$ since the monic local factors are integral and their discriminants and pairwise resultants multiply to $\Delta$ up to sign and squares of the resultants. The traces of integral elements are integral, so Cramer's rule proves the assertion. Differentiating $\Delta z$ now gives $|z'|\le|\Delta|^{-2}$ for integral $z$. For general $z\ne0$ scale by a power of $q$ to an element of norm in $(q^{-1},1]$. If $|\Delta|<1$, the extra factor $q$ is at most $|\Delta|^{-1}$. If $|\Delta|=1$, the monic polynomial has separable reduction. Its local factors define unramified extensions by Hensel lifting, so one can scale to norm exactly one. This proves (1), including when the Gauss residue field is imperfect.

Let $b_q$ be the sum of $-\log|P|$ over the control polynomials (including $\Delta$). It is nonnegative and $\sum_q b_q=O_e(\log(2NH))$: the content of each integral control polynomial divides any nonzero coefficient. The polynomial relations bound the norm of each controlled function by $\exp(b_q)$ since all relation coefficients are integral and the norm of the leading coefficient is at least $\exp(-b_q)$. Apply (1) twice and then $A^{-1}$ to recover the individual summands from $h,h',h''$, using only the first two rows for the critical section. This gives
$$
 \log|h(x_j,Y)|=N\log\max(1,|x_j|)+O_e(b_q).
$$
Indeed the ultrametric triangle inequality gives one direction. In the reverse direction $A^{-1}$ bounds every summand by $\exp(O_e(b_q))|h|$. The factors $f_x,f_y$ and their inverses have already been controlled. Multiplicativity of the Gauss norm gives $|a|\prod_j\max(1,|x_j|)=1$ because $f$ is primitive. The $O_e(1)$ extra powers of $a$ cost $O_e(b_q)$. Consequently
$$
                \log\operatorname{content}(R)
                =-\sum_q\log|R|_q=O_e(\log(2NH)).                       \tag{2}
$$
This step is necessary even for polynomial graphs. For $x=-y+q^b(1+y^2)$ with $q$ odd and $n$ even, the critical polynomial for the graph is divisible coefficientwise by $q^b$. For a general graph $x=P(Y)$ there is a [Lean-checked integer divisibility](GraphContent.lean): the content of $P^nP'+Y^n$ divides the content of $n(YP'-P)P'+YPP''$. For the Fermat resultant itself the [exact content](fermat-resultant.md) is a power of $p$, determined by the reduction of $f$ on the distinguished line.

## The complex circle

Put $\delta=(2N)^{-3}$. On the unit circle remove the arcs within distance $2\delta$ of a root of a control polynomial or of $R$. Their total normalized length is $O_e(N\delta)$: a disk of radius $2\delta$ cuts an arc of length $O(\delta)$ and the total number of roots is $O_e(N)$. At any remaining $y$ the disk of radius $\delta$ avoids all those zeros. Each control polynomial has modulus between $\delta^{O_e(1)}$ and $(2NH)^{O_e(1)}$ on the disk, by factorization with nonzero integer leading coefficient and the coefficient upper bound. Thus every branch is holomorphic there by separability and the nonvanishing of $a$, and the polynomial relations give upper bounds $(2NH)^{O_e(1)}$ for all controlled functions by the ordinary root bound. The function $h$ on each branch has no zero in the disk and satisfies $\log|h|\le L$ for $L=C_e N\log(2NH)$, taking $C_e$ sufficiently large.

For the analytic logarithm $l$ of $h$ in that disk the positive-real-part estimate gives
$$
 |l^{(j)}(y)|\le 2j!\,\delta^{-j}(L-\log|h(y)|),\qquad j=1,2 .
$$
Indeed the positive harmonic function $\Re(L-l)$ has mean $L-\log|h(y)|$ on each centered circle, which bounds its Fourier coefficients. Recover the Taylor coefficients of $l$ and let the radius increase to $\delta$. Since $h'/h=l'$ and $h''/h=l''+(l')^2$, the inverse matrix now gives
$$
 \max_i |h_i(y)|\le (2NH)^{O_e(1)} |h(y)|\big(1+L+\log^-|h(y)|\big)^2,
 \qquad \log^- u=\max(0,-\log u).
$$
The left side is at least $(2NH)^{-O_e(1)}$: use the constant summand for the Fermat section and $Y^n f_x$ for the critical section. Hence $\log^-|h(y)|=O_e(\log(2NH))$. Explicitly, for $v=\log^-|h(y)|>0$ use $e^{-v}(1+L+v)^2\ll (1+L)^2e^{-v/2}$ in the displayed inequality. Substitution, together with the upper triangle bound, yields
$$
 \log|h(x_j(y),y)|=N\log\max(1,|x_j(y)|)+O_e(\log(2NH)).
$$
Jensen's formula in $X$ now gives $\log|R(y)|=N m_X(f(X,y))+O_e(\log(2NH))$ on the retained arcs.

For completeness, removing the other arcs costs $O_e(\log(2NH))$ in the integral. The Sylvester determinant gives $\log^+|R(y)|=O_e(N\log(2NH))$ for $|y|=1$ (its size is $O_e(N)$). Also $m_X(f(X,y))\le \log(C_e H)$ there and $m_X(f(X,y))\ge\log|a(y)|$ except at the finitely many zeros of $a$. For any measurable set of circle length $\sigma\le1/2$ in normalized measure, the integral of $\log^-|y-\alpha|$ over it is $O(\sigma(1+\log(1/\sigma)))$ uniformly in $\alpha$: integrate the bound $\min(\sigma,O(e^{-t}))$ on the length where $|y-\alpha|<e^{-t}$. Factor $R$ and $a$ and use their integer leading coefficients to bound their negative parts in this way. With $\sigma=O_e(N^{-2})$ these estimates suffice. Fubini therefore proves
$$
                       m(R)=N m(f)+O_e(\log(2NH)).                       \tag{3}
$$
By the height formula for a primitive univariate polynomial, (2) and (3) give $N m(f)+O_e(\log(2NH))$ for the sum of the absolute heights of the roots of $R$, including multiplicity. This argument works uniformly as $f$ varies, even if its coefficients grow faster than any function of $N$ fixed in advance.

## Which roots to count

There is a uniform bound $\operatorname{ord}_{Y=\beta}R=O_e(1)$ at every $\beta\ne0$. Work over $\overline{\mathbb Q}((Y-\beta))$ and normalize $v(Y-\beta)=1$. On each algebraic branch, $v(z')\ge v(z)-1$ by a local parameter or by Puiseux series in characteristic zero. The controls and their bounded degrees bound the pole orders of the controlled functions by $O_e(1)$ using their polynomial relations. The direct and inverse matrix bounds above, now for this valuation with $v(Y)=0$, give
$$
                  v(h(x_j,Y))=N\min(0,v(x_j))+O_e(1).
$$
Since not all coefficient polynomials of $f$ vanish at $\beta$, $v(a)+\sum_j\min(0,v(x_j))=0$ by the Gauss norm in $X$. Also $v(a)\le e$. This proves the bound for $R$. At $\beta=0$ large multiplicities can occur and $h(\beta)=0$.

For the critical resultant, outside the zeros of the controls all its roots correspond to the desired critical lifts with their correct multiplicities: the branches in $Y$ are étale, the open conditions hold, and $\det A\ne0$ makes any zero of the two-term sum simple on its branch. Above the control roots, the total root height counted in $R$ is $O_e(\log(2NH))$ by the multiplicity bound and the coefficient bound for the product of the controls. Adding any genuine desired critical points over these same roots costs at most $e$ times their unweighted sum of heights. This proves the second claim.

For the Fermat resultant there are no extraneous finite roots even with multiplicities. Indeed the Fermat equation is monic in $X$. Multiplication by $f$ on its free rank-$p$ algebra over $\overline{\mathbb Q}[Y]$ has determinant $\pm R$. At $Y=\beta$ the Smith normal form over the base DVR identifies the order of the determinant with the sum of the intersection lengths above $\beta$. The equation gives $0\le h([1:x:y])-h(y)\le\log(2)/p$ by the local triangle inequalities. Bézout bounds the total multiplicity by $ep$, proving the first formula with multiplicity.

To remove multiplicities, first discard the fibers where the leading coefficient, discriminant, or the open conditions $x,y,f_x,f_y,xf_x+yf_y$ may fail. The argument with the controls bounds their total contribution by $O_e(\log(2pH))$, also for projective point heights by the preceding triangle bound. On a remaining branch, multiplicity greater than one forces $t^n=r$ by differentiating the Fermat equation. These critical points number $O_e(p)$ by Bézout and their individual intersection multiplicities are $O_e(1)$ by the bound for $R$ at $\beta\ne0$. At such a point the polynomial $f(tY,Y)$ in $Y$ is nonzero since the line $X=tY$ is not a component. Its coefficient height bounds $h(y),h(x)\ll_e 1+\log H+h(t)$ by the root-height estimate. Thus $n h(t)=h(r)\ll_e 1+\log H+h(t)$ and $h(x),h(y),h(r)\ll_e 1+\log H$ for large $p$. Finally $1=y^n(xr+y)$ forces $n h(y)\ll_e 1+\log H$. All repetitions together cost $O_e(1+\log H)$. This proves the distinct-point assertion.

## Consequence for the conditional minimum

The critical-height theorem replaces the entire root-of-unity slicing step in the [large-prime proof](../mirimanoff/dominant-factor.md#consequence-for-the-whole-fermat-curve). For fixed $e$ and positive $m(f)$, one has $\log(2H)=O_e(m(f))$ by the coefficient–Mahler bound and the gap from zero at fixed degree. Apply the remaining near-one height inequality at $w_Q=x_Q^p+y_Q^p$, with fixed slope $1+\epsilon<2$, then the [local discriminant comparison](fermat-conics.tex). Summing the simple-valuation bound gives, uniformly,
$$
 \liminf_{p\to\infty}\frac{\sum_{P\ \mathrm{distinct,\ non\text{-}torsion}}
               \log|\operatorname{Disc}\mathbb Q(P)|}{p^2m(f)}
        \ \ge\ \frac{1-\epsilon}{1+\epsilon},
$$
where the numerator runs over closed points, one per orbit. The error in replacing the critical height is $O_e(p\log(2pH))$, which is negligible on this scale. The fixed-slope degree error in the near-one bound is also negligible, as in the earlier proof. In particular any $\epsilon<1/3$ suffices against a balanced split with upper coefficient $1/2$. Letting $\epsilon$ decrease still gives the dominant-orbit conclusion. The coarse lower bound on non-torsion degrees and the arithmetic step forcing simple valuations of $w_Q-1$ continue to use the supplied height hypothesis. The [explicit specialization to lines and conics](critical-cutoff.md) gives the new finite threshold under both supplied inequalities.
