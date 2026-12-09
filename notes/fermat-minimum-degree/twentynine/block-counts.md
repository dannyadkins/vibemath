# Bounding sextic permutation orbits with separate cyclic quotients

Put $Y_p=F_p/S_3$. The following upper bounds on $\#Y_p(\mathbb Q)$ use neither $abc$ nor the odd class-number assumption. To translate them to all sextic closed points on $F_p$, use the [low-degree classification](higher-divisors.md) with its odd class-number hypothesis. Apart from the rational cusp orbit and standard quadratic orbit, every rational quotient point produces a single closed sextic. Any proper splitting or multiplicity would contribute a closed point of degree at most three, and the only such points belong to the two known fibers. Conversely every closed sextic is a full permutation fiber by that classification. Thus in the last row we subtract two. The entries are upper bounds on the number of Galois orbits, with each orbit counted once.

| Prime | 29 | 31 | 41 | 43 | 47 | 53 |
|---|---:|---:|---:|---:|---:|---:|
| Rational points on the quotient modulo 5 | 6 | 4 | 6 | 6 | 6 | 6 |
| Bound on total common vanishing | 5 | 5 | 8 | 8 | 9 | 11 |
| Rational points over the rationals, at most | 12 | 10 | 16 | 16 | 18 | 20 |
| Sextic closed points, at most | 10 | 8 | 14 | 14 | 16 | 18 |

The subsequent [two-adic computation](../sextic-points/) sharpens the entry at 29 to at most seven rational points and, under the same class-number hypothesis, five sextic closed points. The [rank and residue calculation](../sextic-points/rank29.md) further improves these bounds to five rational quotient points and three sextic closed points.

## Keeping the rank bounds separate

Use the [cyclic quotient correspondences](permutation-quotient.md) from the Jacobian of $Y_p$ to the Jacobians of the Fermat quotients. For each orbit of weight lines pick its representative $(1,r,-1-r)$ up to permutation. The cotangent image $V_r$ is spanned by alternants indexed by $a<b<c$, $a+b+c=p$, whose weight lines belong to that orbit. The rank of the rational group in the target bounds the number of independent conditions imposed on $V_r$ by annihilating the logarithms of rational divisor classes. Indeed push a class into the target and pull back its pairing with target forms. For these regular primes, with twist parameter one, Shu bounds this rank by
$$
R_r=\begin{cases}
(p-7+2\chi(B))/4 & p\equiv1\pmod4,\\
(p-9-2\chi(B))/4 & p\equiv3\pmod4,
\end{cases}\quad
B=\frac{u^{p-1}-1}{p}\frac{2r}{(r+1)^3},\qquad u=\frac{r^r}{(r+1)^{r+1}} .
$$
Reduce $B$ modulo $p$. Shu takes $\chi(0)=-1$. The certificate verifies regularity by the Bernoulli numerators. [Shu, Theorem 4.16 and Corollary 4.18](https://arxiv.org/pdf/1809.09285)

In weighted coordinates $(s,b_0,c_0)$ of weights $(1,2,3)$ use the Newton sum $N_p$. After division by the Vandermonde, the alternant of $(a,b,c)$ becomes the Schur polynomial
$$
c_0^{a-1}\bigl(h_{c-a-2}h_{b-a-1}-h_{c-a-1}h_{b-a-2}\bigr).
$$
Here $h_j$ is the complete homogeneous symmetric function, with $h_{-1}=0$. This is the two-row Jacobi–Trudi identity after removing the common power of the coordinate product from the alternant. These give independent reductions modulo five in each block. Multiplication by the Vandermonde recovers alternants with disjoint monomial supports. Their degree as adjoint numerators is $p-3<p$, so no relation is introduced by the Fermat equation. The quotient and canonical lattice have good reduction at five since the action is tame. The integral span of the Schur differentials in each block is primitive by this independence. Intersecting it with the rational-log annihilator therefore gives a reduced subspace of codimension at most $R_r$ in the block, contained in the reduction of the global annihilator. Saturation here follows by intersecting a lattice with a characteristic-zero linear subspace.

## Finite jet test

Enumerate $Y_p(\mathbb F_5)$ using $N_p=0$ in weighted coordinates. The chart $s=1$ is ordinary affine space. At $s=0$ and $b_0 c_0\ne0$ the unique representative is $(0,i,i)$ with $i=b_0^3/c_0^2$, and the two coordinate points are also tested. This also counts the residue points directly at $p=31$, where $31\mid 5^3-1$.

For each rational residue point $P$ let $n_P$ be the common vanishing order of the global reduced annihilator, taking the minimum over its forms. Any order conditions $0\le m_P\le n_P$ therefore impose rank at most $R_r$ on each block. In a chart fixing one nonzero weighted coordinate we solve the curve equation in a variable with invertible partial derivative by truncated power series. The differential numerators have the common residue factor, a unit times the differential of the free parameter. At the two coordinate points the chart covers the coarse quotient with index $e=2$ or $3$. The remaining parameter transforms by a primitive stabilizer character. Order $m$ on the quotient requires the vanishing of coefficients $e-1,2e-1,\ldots,em-1$ upstairs. The common unit is invariant here, since it has nonzero constant term and transforms by a character. Equivalently one can impose vanishing through order $em+e-2$ on the numerator, whose nonzero terms have index $e-1$ modulo $e$. The verifier checks the character constraint over the full calculated precision. [Weighted residue calculation](../thirteen/sextic-orbits.md)

Let $M$ be the bound on total common vanishing in the table. For every distribution $\sum m_P=M+1$, some block of jet rows has rank exceeding its own $R_r$. Thus $\sum n_P\le M$. Stoll's local zero bound on each rational residue disk is $1+n_P+\delta(1,n_P)$ with $\delta(1,n_P)\le\lfloor n_P/3\rfloor$ at five. Summing gives $\#Y_p(\mathbb Q)\le\#Y_p(\mathbb F_5)+M+\lfloor M/3\rfloor$. [Stoll, Lemma 6.2 and Theorem 6.4](https://arxiv.org/pdf/math/0603557)

Run the [certificate](quotient_jets.py) separately for each exponent with python-flint. The point counts are computer-assisted proof drafts. The calculation gives no list of the additional rational points.

```sh
for p in 29 31 41 43 47 53; do
  python quotient_jets.py "$p" || exit 1
done
```
