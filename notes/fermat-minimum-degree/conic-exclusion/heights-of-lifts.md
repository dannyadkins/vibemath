# Heights of individual lifts on moving plane curves

Let $f(T,Y)$ be primitive in $\mathbb Z[T,Y]$, irreducible over $\mathbb Q$, of bidegree $(s,r)$ with $r\ge1$. Write $M=m(f)$ for logarithmic Mahler measure. Let $t$ have degree $D$ over $\mathbb Q$ and absolute logarithmic height $h(t)$. Set $z=h(t)+\log(2D)/D$.

**Manuscript theorem.** If $D$ exceeds a constant depending only on $r,s$ and $z\le1/2$, then for *every* root $f(t,y)=0$,
$$
 \left|h(y)-\frac{M}{r}\right|
 \ll_{r,s} (1+M)\sqrt z+\sqrt{z\log(2/z)}. \tag{1}
$$
All constants are uniform in the coefficients. The proof assumes no conjecture. In particular, for a fixed equation and a sequence of distinct base values of height tending to zero, every choice of lifts has heights tending to $M/r$. For a moving equation the absolute error in (1) is $o(1+M)$ in that regime. This gives both sides of a finite-degree estimate, including specializations with several rational factors. The proof uses two interpolation determinants.

## A uniform bound for the minimal polynomial on the unit circle

Let $g$ be the primitive integer minimal polynomial of $t$, with positive leading coefficient $a$ and roots $t_i$. Put $U=\max_{|u|=1}|g(u)|$. For every $1\le k\le D$,
$$
 k\log U\le (D+k-1)D h(t)+\tfrac{D+k}{2}\log(D+k)
      +\sum_{j=0}^{k-1}\log\binom{D+k-1}{j}.                           \tag{2}
$$
Indeed form the square matrix of evaluations of monomials of degree less than $D+k$ at the $D$ roots and their divided derivatives of orders $0,\ldots,k-1$ at a point $u$ on the unit circle. Its determinant in absolute value is
$$
 \prod_{i<i'}|t_i-t_{i'}|\prod_i|u-t_i|^k .
$$
This follows from the ordinary Vandermonde determinant by coalescing the $k$ extra rows at $u$ and dividing out their internal Vandermonde. Each root row has Euclidean norm at most $\sqrt{D+k}\max(1,|t_i|)^{D+k-1}$, and the order-$j$ row has norm at most $\sqrt{D+k}\binom{D+k-1}{j}$. The discriminant of the primitive polynomial is a nonzero integer, so its root Vandermonde is at least $a^{-(D-1)}$. The leading coefficient in $g(u)^k$ contributes $a^k$. Hadamard's inequality and $m(g)=D h(t)$ now give (2), including for a nonmonic $g$.

Choose $k=\lceil D\sqrt{z/\log(2/z)}\rceil$. For large $D$ this is at most $D$ in the stated range. Since $z\ge\log(2D)/D$, rounding changes its size by at most a bounded factor. The binomial sum is $O(k^2\log(2eD/k))$, since $j\log(e(D+k)/j)$ is increasing for $j\le k$. After division by $kD$, the first two terms of (2) are $O(Dz/k)$, and the last is $O((k/D)\log(2eD/k))$. Consequently
$$
                 \frac{\log U}{D}\ll\sqrt{z\log(2/z)}.                 \tag{3}
$$
The upper bound for the full fiber below only needs (3). Circle equidistribution of a fixed small-height sequence is classical. [Bilu, *Limit distribution of small points on algebraic tori*](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf)

## The full fiber and each of its orbits

The leading coefficient in $Y$ and the resultant with $f_Y$ are nonzero polynomials in $T$ of bounded degree. Once $D$ exceeds those degrees every fiber over every $t_i$ is reduced, affine in $Y$, and smooth on the curve. The full set of $rD$ pairs decomposes into rational Galois orbits of degrees $N_j$ with $D\le N_j\le rD$. For a representative $(t,y_j)$ of each orbit the [rectangular interpolation inequality](critical-interpolation.md#heights-above-a-coordinate-of-small-height) gives
$$
                  h(y_j)\ge M/r-O_{r,s}((1+M)\sqrt z).                 \tag{4}
$$

Let $R(Y)=\operatorname{Res}_T(f(T,Y),g(T))$. It is a nonzero integer polynomial. Up to sign it equals $a^s\prod_i f(t_i,Y)$. Its roots count all $rD$ second coordinates with multiplicity, even when some are equal, so $\sum_j N_j h(y_j)\le m(R)$ by the univariate height formula and Gauss's lemma.

For any complex $w$, $|g(w)|\le U\max(1,|w|)^D$ by the maximum principle applied to $g$ and its reverse. Factor $f(T,v)$ in $T$ for $|v|=1$ outside the finitely many degree drops. The other product formula for the resultant gives
$$
        \log|R(v)|\le D\,m_T(f(T,v))+s\log U .
$$
Integration around the circle gives $m(R)\le D M+s\log U$. Thus the full fiber mean is at most $M/r+O_{r,s}(\sqrt{z\log(2/z)})$. Every orbit has weight at least $1/r$ in this mean. Subtracting (4) for all the other orbits proves (1). For the fixed-equation limit, Northcott's theorem gives $D\to\infty$.

## A split family with a growing coefficient

Take $f=(Y-aT)^2-T$, with integer $a\ge2$, and put $t=\zeta^2$ for a primitive root of unity of odd prime order $\ell$. Although the curve is irreducible, both $y=a\zeta^2+\zeta$ and $y=a\zeta^2-\zeta$ already belong to $\mathbb Q(\zeta)$. The circle average of the two branch logarithms gives $m(f)/2=\log a$: on writing $T=e^{2i\theta}$, the root moduli are $|ae^{i\theta}\pm1|\ge1$ and each logarithm has mean $\log a$. The exact heights on the two branches are $\log|\Phi_\ell(-a)|/(\ell-1)$ and $\log|\Phi_\ell(a)|/(\ell-1)$, respectively, by the same archimedean inequality and the cyclotomic norm. They can differ at finite degree. Both tend to the predicted value, with error $O(1/\ell)$ uniformly for $a\ge2$ by the geometric-series formula. [Exact norm and determinant checks](check_critical_interpolation.gp)
