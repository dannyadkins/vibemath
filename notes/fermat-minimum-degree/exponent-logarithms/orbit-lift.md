# Permutation symmetry in characteristic zero

**Research draft.** Let $p\ge11$ be regular and $F_p$ the Fermat curve $X^p+Y^p+Z^p=0$. Put $P=p-1=2g$. This argument uses [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md) and the [first descent for the three logarithm equations](first-descent.md). It works at any exponent with those inputs. It requires no orbit ranks, higher descent or standard-disk matrices. The arithmetic and geometric arguments need independent review.

[The fourth moment](fourth-lift.md) extends the degree bound to $(p+13)/2$ when $p\ge29$.

**Theorem.** If a noncuspidal point of $F_p$ has degree at most $(p+3)/2$, every coordinate permutation of the point is a Galois conjugate. Unless it is a member of the standard pair, its degree is a multiple of six and its field has a group of automorphisms isomorphic to $S_3$. Every such point outside the pair has at least one nonstandard reduction.

In particular this would answer [Tzermias's Question 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/83103#page=1) for all regular primes $p\ge11$. The question asks for containment in the other direction through degree six. In that range the two orbits coincide, also for the standard pair. The assertion for points on the distinguished line has a separate history, see [Helou's theorem as discussed by Tzermias](https://doi.org/10.4153/CMB-2007-030-7).

## Two divisors with the same noncuspidal reductions

Take rational effective divisors $D,E$ of degrees at most $d=g+2$ with **the same noncuspidal reductions counted with multiplicities**. We prove they are identical after deleting all actual cusp centers. Here the degrees need not agree. Write $M$ for the common noncuspidal mass.

If $M=0$, compare each divisor separately with its cusp centers by [the uniqueness lemma](rigidity.md#uniqueness-lemma). Otherwise the common torus data are permutation invariant. The smallest orbit on the line has size two, attained only at the two sixth roots. Indeed no projective point on the line is fixed by all permutations, and a point with orbit size two is fixed by a three-cycle. Its two possible nontrivial eigenlines give exactly the standard pair. Consequently $M\ge2$, every node has size at most $M/2\le g$, and if there are only two nodes their sizes agree.

At each cusp add copies of its rational center to whichever divisor has fewer reductions there, making the new count the maximum of the two. Now the padded divisors have the same degree and reduction. Every cusp cluster has size at most $d-M\le g$. The total degree *after* padding may be larger than $p-2$. This does not affect the [first differing digit argument](rigidity.md#the-first-differing-digit) for the following reasons.

* The individual points have ramification index at most $d<P$. The unramified centers and branch parameters therefore work unchanged.
* At each cluster (108) applies to the two possibly noncentral sets of parameters. The bounds at the torus nodes require only size at most $g$. At a cusp of size $s\le g$ there are no corrections even for a difference. In (2) for $1\le j<P$, $a+pj>(j+1)s$, so the valuation of $\Delta S_{a+pj}$ is at least $n+j+1$. For $j\ge P$ use the same tail estimate as in the uniqueness lemma.
* The difference is a rational degree-zero divisor. The global logarithm conditions apply to the class independently of the sizes of its positive and negative parts.

Assume there is a difference. In the first nonzero digit consider $W_{-1}$, writing $u$ for the quotient parameter. In the notation of [(23)](poles.md#the-five-sets-of-columns), the torus columns at $x$ are
$$
                      (u-x^p)^r B_{r-1}(x;u),\qquad 0\le r<s .
$$
The pole cost below includes the number of parameters that must be temporarily omitted. Use $(z)_+=\max(0,z)$.

| Cluster of size $s>0$ | Pole cost | Indices left after $W_{-1}$ |
|---|---:|---|
| Cusp | $s-1$ | cusp index one |
| Torus, $x\in\mathbb F_p$ | $(s-2)_+$ | $r=0$ and possibly $1$ |
| Torus, $x\notin\mathbb F_p$ | $(2s-3)_+$ | $r=0$ |

Here $r=0$ vanishes since $B_{-1}=\ell(x)=0$. At $x$ outside the prime field the term $r=1$ has a simple pole, and each $r\ge2$ has order $2r-1$ by the leading term of (23) since $x-x^p\ne0$. At $x$ in the prime field omit $u=x$ only for $s\ge3$. The term $r=1$ vanishes everywhere and $r=2$ is $x(1-x)$ off the omitted argument, zero there. Each $r\ge3$ has order $r-2$. This gives the second cost including one omitted parameter if needed. The torus terms are bounded at infinity by (23). At the cusps use (22).

For the three cusp clusters the sum of costs is at most $2(d-M-1)_+$. In fact taking the maximum of two sizes costs at most the sum of their separate costs, and each original divisor saves at least one if it has any cusp reductions. For each torus node the saving from $2s$ is at least $\min(2s,3)$. Thus if $M\ge3$ the total saving on the torus is at least six. Either there are at least three nodes, or there are two nodes of equal size at least two. The total cost is then at most $2(d-M)+2M-6=2g-2$. If $M=2$ the torus cost is zero and the cusp cost is at most $2(d-3)=2g-2$.

In either case the cost is less than $p-2$. The rational function is identically zero. Descend through distinct positive orders at each pole and restore the omitted equations to kill the $r=2$ terms at the prime-field nodes by their jumps, as in [the negative moment calculation](pencil.md#the-negative-moment). This proves the last column of the table.

Apply $W_0$ to what remains. There are at most $M$ remaining torus indices, and at most three simple cusp terms. These cusp terms cost at most two poles, since the third is constant. Each occupied prime-field node costs at most the number of remaining indices there, including the omission of its own argument. If there are any cusp terms, then $M\le d-1$ and the cost is at most $M+2\le d+1$. Otherwise it is at most $d$. Thus the cost is at most $g+3<2g-1$ even at $p=11$. The [middle equation argument](rigidity.md#removing-and-restoring-the-prime-field-nodes) now forces every coefficient to vanish, a contradiction. This proves the comparison.

## Consequences for the point field

Apply the comparison to the Galois orbit divisor of the given point and its image under any coordinate permutation. The hypothesis on torus reductions holds by the symmetry in reduction, so the two divisors coincide. Also, if all reductions are standard, the comparison with the standard pair taken with the indicated common multiplicity proves the divisor consists of the pair.

A transposition stabilizing a torus point forces two coordinates equal. Then the ratio of the third to either of these has $p$th power $-2$, impossible in degree below $p$ by Eisenstein's criterion at two. A stabilizing three-cycle gives exactly the standard pair since the all-equal point is not on the curve. Thus outside the pair the $S_3$ action on the conjugates is free, proving divisibility by six. Each permutation acts by a field automorphism on the closed point since it preserves that closed point as a subscheme over $\mathbb Q$. Concretely the ratios of the permuted coordinates generate the same field and are the image of the original ratios under a Galois embedding. Pullback, with inversion of the permutation for the action convention, gives an injection of $S_3$ into its automorphism group. The field is therefore Galois of degree six over the corresponding fixed field.

Some consequences in the stated range follow immediately.

* A number field $K$ of degree at most $(p+3)/2$ with $6\nmid[K:\mathbb Q]$ has no non-torsion Fermat point. Neither does any abelian $K$ in this degree range since every subfield of an abelian extension is abelian Galois.
* A degree-six point must be defined over an $S_3$-extension and gives a rational point on the quotient by coordinate permutations. More generally, away from the pair the quotient point has degree exactly one sixth of the point degree. Indeed its conjugates are the permutation orbits of the original conjugates.
* Let $f$ be the least factor degree in $\mathbb F_p[T]$ of the invariant [polynomial $T_p$](moments.md#one-variable-for-each-geometric-orbit). Then every non-torsion point has degree at least $\min(g+3,6f)$. In the theorem's range the reduction contains a nonstandard node. For each such node the stabilizer acts freely on its geometric preimages among the conjugates. Thus its multiplicity is a multiple of the stabilizer order. Every permutation orbit in reduction contributes at least six, including the orbit of size three when present. Frobenius carries the orbit invariant through all the conjugates of one root of $T_p$, giving at least $f$ different orbits.

## Every rational line other than the distinguished one

Let $L$ be any rational line other than $X+Y+Z=0$.

1. If $L$ avoids the rational cusp centers, the intersection with $F_p$ is a single closed point of degree $p$.
2. If $L$ passes through a cusp center, it either is the tangent there and cuts out $p$ copies of that cusp, or its residual intersection after removing the cusp is a single closed point of degree $p-1$.

Indeed the line meets at most one cusp center since each two span the distinguished line. At a cusp the tangent has intersection multiplicity $p$ and any other line through it has multiplicity one. If the divisor left in either case were reducible over $\mathbb Q$, including a repeated closed point, some component would have degree at most $g$. This component cannot be a cusp, because all other points with a zero coordinate have degree $p-1$. It cannot be the standard pair, since the line joining that pair is the distinguished line. The theorem makes all coordinate permutations of a point on this component lie on $L$. The coordinates are distinct. Subtracting the line equations before and after swapping the first coordinate with each other one forces all three coefficients equal, a contradiction.

This line result leaves the residual factor on the distinguished line itself open in general. It does not assume or imply its irreducibility. In the [computed range](rigidity.md) the same argument also gives the conclusion for irregular exponents by the verified arithmetic inputs to the proof draft.

## Checks and scope

[OrbitLift.lean](OrbitLift.lean) checks the total cost using an arbitrary finite set of torus nodes, the cusp padding bound, the degree budgets and the line coefficient argument. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/OrbitLift.lean` from `notes/uniform-fermat/lean`. The link to the curve is a manuscript proof. In particular the field and divisor statements and the descent and analytic arguments behind the sampled equations are outside Lean.
