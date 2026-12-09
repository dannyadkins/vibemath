# Rational permutation orbits on Fermat curves at regular primes

Let $F_p$ be the smooth plane curve $X^p+Y^p+Z^p=0$, let $Y_p=F_p/S_3$ over $\mathbb Q$, and take $p\ge11$ prime. Write $g=(p-1)(p-5)/12$. For every **regular** $p$ the following proof draft gives
$$
\operatorname{rank}\operatorname{Jac}(Y_p)(\mathbb Q)\le g/2.
$$
In particular, for $p\ne31$ the number of rational points on $Y_p$ is at most $6+g+\lfloor g/3\rfloor$. For $p=31$ it is at most $8+g+\lfloor g/5\rfloor$. These bounds use published descent and Chabauty theorems, independently of the uniform $abc$ and class-number hypotheses in the other drafts. They count the rational unordered triples. Covering all sextic points on $F_p$ also requires proving the orbit condition in Tzermias's Question 1.1 for that exponent. [Tzermias](https://www.impan.pl/shop/en/publication/transaction/download/product/83103)

A [calculation using the cyclic quotients separately](block-counts.md) improves the bound at 29 to 12 rational quotient points and, under the odd class-number assumption, ten sextic closed points. It also covers 31, 41, 43, 47 and 53.

Using the aggregate rank alone at $p=29$ we obtain $\#Y_{29}(\mathbb Q)\le65$. Combined with the [degree-six descent](README.md) under its odd class-number assumption, **at most 63 closed points of degree six** can occur on the Fermat curve. This is a cardinality bound. Identifying which rational points occur remains an arithmetic problem.

## The quotient and its differentials

On the chart $s_1=X+Y+Z\ne0$ normalize $s_1=1$. Write $B=s_2$ and $C=s_3$ for the other elementary symmetric polynomials in the normalized coordinates. Permuting the three roots of $T^3-T^2+BT-C$ gives the quotient on this chart. Its equation $N_p(B,C)=0$ is obtained from the Newton power sums in the [descent note](README.md). It is geometrically irreducible since its pullback to the plane $X+Y+Z=1$ is the irreducible dehomogenized Fermat polynomial and nonconstant polynomials in $B,C$ pull back to nonconstant polynomials.

Each transposition fixes $p$ geometric points with two equal coordinates and the opposite-coordinate cusp. Each nontrivial 3-cycle fixes the two projective cube-root points. Riemann–Hurwitz gives $2g(F_p)-2=6(2g(Y_p)-2)+3(p+1)+4$, hence $g(Y_p)=g$. The regular differentials on the quotient pull back to the invariant canonical forms on $F_p$. The plane adjunction presentation writes these as residues of a degree-$(p-3)$ form times the projective volume form divided by the Fermat polynomial. The volume form transforms by the sign of the permutation. The invariant numerators are thus alternating polynomials, or equivalently the Vandermonde times symmetric polynomials of degree $p-6$. In the affine $(B,C)$ model this gives, up to a common nonzero constant, the basis
$$
B^j C^k\,\frac{dB}{\partial N_p/\partial C},\qquad 2j+3k\le p-6.
$$
Indeed the Jacobian of the two symmetric coordinates on the sum-one plane is the Vandermonde up to sign. This description on the smooth locus represents differentials on the smooth projective quotient by the preceding adjunction argument.

The supplied effective Mordell inequality gives a separate conditional height bound for this model. With $s_1$ of weight one, $B$ of weight two, and $C$ of weight three, Newton's recursion gives ordinary degree at most $\lfloor p/2\rfloor$ after $s_1=1$. The same recursion bounds the sum of the absolute coefficients by $3^p$. The geometrically irreducible model has the genus just computed. Applying the plane inequality over $\mathbb Q$ at $p=29$, with degree bound 14 and logarithmic coefficient height at most $29\log3$, gives
$$
\max(h(B),h(C))\le 210^{2\cdot10^9}(1+29\log3)+210^{4\cdot10^{16}}.
$$
This would make direct rational enumeration terminate. The height cutoff exceeds practical search ranges by many orders of magnitude.

## Rank from cyclic quotients

Over $\mathbb Q(\zeta_p)$ the diagonal character of the adjoint monomial $X^{a-1}Y^{b-1}Z^{c-1}$ times the volume form is labeled by $(a,b,c)$ with positive entries and $a+b+c=p$. A transposition of the variables also changes the sign of the volume form. Thus the quotient has one alternating sum for each unordered triple of distinct entries, with zero contribution from repeated entries.

Group the nonzero triples with sum zero modulo $p$ into lines under nonzero scalar multiplication, then take permutation orbits of the lines. For each representative $\ell$, the kernel of its diagonal character in the projective diagonal group gives a cyclic quotient $f_\ell:F_p\to H_\ell$. The kernel subgroup scheme and the map are defined over $\mathbb Q$; in the affine Fermat model the quotient is the familiar $v^p=t^a(1-t)^b$ up to coordinate signs. The differentials pulled back from $H_\ell$ are exactly the monomial weights on that line. Indeed invariance under the kernel is equivalent to the character being a multiple of its defining character. Each $H_\ell$ has genus $(p-1)/2$. [Gross–Rohrlich, §1](https://doi.org/10.1007/BF01403161)

With $\pi:F_p\to Y_p$, use the rational homomorphisms $(f_\ell)_*\pi^*:\operatorname{Jac}(Y_p)\to\operatorname{Jac}(H_\ell)$. On forms the correspondence sends a weight to its permutation trace, up to a fixed nonzero factor after pullback to $F_p$. All the alternating sums with distinct entries occur. Hence the product over one representative per orbit of distinct-entry lines has finite kernel, by surjectivity on cotangent spaces in characteristic zero.

There are $p-2$ lines with nonzero entries, obtained by normalizing the first entry to one. Three of these have repeated entries. For the remaining $p-5$, a transposition cannot fix a line: its unswapped nonzero entry forces the scalar to be one. A 3-cycle fixes two lines when $p\equiv1\bmod3$, given by the two primitive cube roots modulo $p$, and none otherwise. Those two form one permutation orbit. Thus the number of cyclic factors needed is $(p-5)/6$ for $p\equiv5\bmod6$ and $(p-1)/6$ for $p\equiv1\bmod6$.

For a regular prime, Faddeev's Selmer bound as stated in Gross–Rohrlich Proposition 4.1 gives rational rank at most $(p-5)/4$ for each cyclic quotient. This upper bound allows both values of the quadratic character in the proposition and its tame case. The number of factors is at most $(p-1)/6$. Multiplication proves the claimed rank bound $g/2$. At $p=29$ the four representative weights are $(1,2,26),(1,3,25),(1,4,24),(1,8,20)$. Each spans fourteen independent quotient differentials after alternating, so the product correspondence is an isogeny in this case. Regularity of 29 also follows by checking the numerators of $B_2,B_4,\ldots,B_{26}$. Each factor has rank at most six, giving total rank at most 24 in genus 56. [Gross–Rohrlich, §4, Proposition 4.1](https://doi.org/10.1007/BF01403161)

## The point count

For a prime $q\nmid6p$ the smooth proper Fermat model has a smooth quotient over $\mathbb Z_q$: the action is tame, invariants commute with reduction by averaging, and a quotient of a smooth curve over a perfect field by a finite group is smooth. The quotient is flat by torsion-freeness. If $p$ divides none of $q^i-1$ for $i=1,2,3$, then $\#Y_p(\mathbb F_q)=q+1$. In fact a Frobenius-stable permutation orbit has a representative $P$ with $\mathrm{Frob}(P)=\sigma P$. It is defined over an extension of degree dividing the order of $\sigma$, which is 1, 2 or 3. Coordinatewise $p$th powering identifies the points of $F_p$ with the points of the line $X+Y+Z=0$ over each of these three fields. The bijections and their inverses commute with permutations and Frobenius on their union, so they identify the rational quotient points. The line quotient by $S_3$ has genus zero and a rational cusp image, giving $q+1$ points.

For $p\ne31$ one may take $q=5$. For $p=31$ one may take $q=7$. At a prime of good reduction the refined Chabauty bound over $\mathbb Q$ is
$$
\#Y_p(\mathbb Q)\le\#Y_p(\mathbb F_q)+2r+\lfloor2r/(q-2)\rfloor,
$$
where $r=\operatorname{rank}\operatorname{Jac}(Y_p)(\mathbb Q)<g$. This follows from Stoll's Corollary 6.7 and Lemma 6.2, with absolute ramification index one. Substitution gives the uniform bounds above. At 29 take $q=7$. The residues $7,7^2,7^3$ modulo 29 are $7,20,24$, so the bound is $8+48+\lfloor48/5\rfloor=65$. The rational cusp orbit and the quadratic torsion orbit give two distinct rational quotient points. Each further rational point gives at most one free sextic orbit. [Stoll, §6](https://arxiv.org/abs/math/0603557)

The three hyperelliptic projections in the local sieve vanish identically on the permutation families. The four cyclic correspondences above supply independent differential spaces on those same families. To determine the rational points, one still needs enough information about rational divisor classes, or their local Selmer images, to identify usable annihilating differentials and evaluate them.
