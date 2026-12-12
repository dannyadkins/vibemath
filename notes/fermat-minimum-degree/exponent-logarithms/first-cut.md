# Comparing rational lifts close to the exponent

**Research draft.** Let $p\ge11$ be regular. Consider rational effective divisors on $X^p+Y^p+Z^p=0$ of degree $d\le p-6$. Write $K$ for the number of reductions at cusps, $m$ for the number at noncuspidal points in the prime field, and $M=d-K-m$ for the number outside the prime field. Count with multiplicities. For each occupied node $x$ outside the prime field write $s_x$ for its multiplicity, and put $H=\max_x s_x$, or zero if none occur.

There are two applications with the same bounds.

* **Uniqueness.** Take $D=d$. A rational effective divisor of this degree with the same reduction is identical to the original divisor.
* **Symmetry.** For the orbit divisor of one noncuspidal closed point take $D=d+K/2$. Every coordinate permutation of the point is a Galois conjugate. Outside the standard pair the point has a nonstandard reduction, its degree is divisible by six and its field has a subgroup of automorphisms isomorphic to $S_3$.

For either conclusion it suffices that **any one** of the following conditions hold, with the corresponding value of $D$.

1. $D\le p-5$ and $H\le7$.
2. $H\ge8$ and
$$
                           (H+3)^3\le108(p-D-2).                              \tag{183}
$$
3. $D\le9p/10$ and $H\le\sqrt p/100$.

More precisely, when $D\le9p/10$, a failure requires **more than $p/50$ conjugates counted with multiplicity on at most $2\sqrt p$ nodes** outside the prime field. For a general divisor the count is of geometric points with multiplicity. The set of nodes can be taken stable under permutations and Frobenius. There is a version for every fixed proportion $D/p<1$ below. In particular when there are no cusp reductions, the same degree bounds apply to uniqueness and symmetry.

This extends the [concentration argument](concentration.md). The key is to measure the lengths at the first differing level before choosing a moment relation. The new relations make the pole cost in the preceding test at most the cluster size, or only slightly larger, away from a controlled set. All statements depend on the earlier arithmetic and local calculations and need independent review. They do not exclude all low-degree permutation-invariant points.

## Measuring the surviving columns

For $p<10000$ use the [finite classification](ten-thousand.md). Indeed reduction determines the number of copies of the residual line orbit by any simple nonstandard reduction, then the standard part directly. The line orbit is permutation invariant. Henceforth take $p>10000$. We prove the claims by assuming failure.

In the uniqueness case compare the two divisors. In the symmetry case order the cusps by decreasing counts. Compare with the transposition of the last two cusps if that comparison fails. Otherwise compare with the transposition of the first two, which must then fail. Use the [same padding and first difference](fourth-lift.md#a-comparison-in-terms-of-the-reductions) as before. The proof for two divisors uses exactly that calculation without padding, including its correction bound for the difference of two cusp clusters. By [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md) each torus multiplicity is at most $g=(p-1)/2$. Actual cusps can first be removed when applying that symmetry statement.

For each $x$ outside the prime field, take the number one plus the greatest index with nonzero column coefficient in this first difference, or zero if none. Define $h_x$ to be the **maximum of these lengths over its entire permutation and Frobenius orbit**. Then $0\le h_x\le s_x$ by symmetry of the original reduction. These lengths work at once for every moment, since the triangular change in [(109)](rigidity.md#the-first-differing-digit) does not depend on the moment.

Write $F_i=W_{-i}$ and $v_+=\max(0,v)$. For integers $3\le k\le N\le g-3$ put
$$
                         U(k)=m+\sum_x(2h_x-2k-1)_+ .
$$
Use a sampled zero $\sum_{i=k}^N Q_i F_i$ from a family stable under permuting the three variables of the binary forms $Q_i$ on the sum-zero plane, with homogeneous degrees $N-i$. A sufficient condition for each such sampled zero to be a rational identity is
$$
                         U(k)+(D-d)+K+N+2\le p.                              \tag{184}
$$
Indeed off the prime field use the effective lengths in the [pole count](concentration.md#removing-the-low-moments), with order $2(r-i)+1$ at column $r\ge i$. The stable bound is $(2h_x-2k-1)_+$. At prime-field torus nodes keep the original multiplicity bound including omissions. For a comparison of divisors with identical reduction, the unpadded cusps cost at most $K$ and the allowance at infinity is $N-1$. The total is at most $p-3$. For the transpositions (184) is exactly [the reflected bound (170)](concentration.md#two-comparisons-in-order), applied with these stable torus costs.

With $k=N=3$ use $F_3$ itself. Rational vanishing contradicts the first difference by [descending the lower moments](fourth-lift.md#a-comparison-in-terms-of-the-reductions). Thus (184) **fails** at $k=N=3$. This proves assertion 1 since $U(3)\le m+M$ when $H\le7$. It also shows that $d>g+1$ in all failure cases. In fact for $d\le g+1$, if every $h_x\le3$ then $U(3)=m$ and $m+3K/2+5\le p$. Otherwise $U(3)\le m+2M-7$ so (184) holds as well.

## The first successful bound

Choose an integer $b\ge4$. For each $4\le k\le b$ choose an integer $q_k\ge0$. We will arrange a nonzero tuple giving a sampled zero with indices
$$
                         k\le i\le J_k=2k-1+2q_k .
$$
Use $N_3=3$ and nondecreasing $N_k$ with $J_k\le N_k\le g-3$. A sufficient dimension condition, writing $q=q_k$, is
$$
                  (q+1)(N_k+1)>k(k+1)/2+q(2k+q).                             \tag{185}
$$
Indeed take the [common relations (81)](homogeneous.md) for odd $k\le j\le J_k$ multiplied by arbitrary forms of degrees $N_k-j$. Kill the coefficients of every even $F_l$ with $2\le l<k$. Each odd input gives $N_k-j+1$ scalar unknowns and each such even index costs $N_k-l+1$ linear equations. For $q=0$ there is one more odd index than even indices, and the sum of the odd indices exceeds the sum of the even ones by $k(k+1)/2$, by summing the two progressions in either parity. The $q$ added odd indices sum to $q(2k+q)$. This proves (185) suffices. The odd moments only occur on their own left sides, so the coefficient tuple is nonzero. Take the tuple over the prime field. All permutations of its multipliers work because the common coefficients are symmetric.

Suppose $k$ is the first integer through $b$ satisfying (184) with $N=N_k$. It is at least four. Take the least $i$ with $Q_i\ne0$. If $i<J_k$, let $E$ be the set of occupied nodes off the prime field where every permuted $Q_i$ vanishes to order at least two. If $i=J_k$, the tuple only uses the last odd equation. No lower coefficient remains, so the equation already says $F_{J_k}=0$ on the samples. Indeed its original multiplier times each lower coefficient is identically zero as a polynomial, and the multiplier is nonzero. Use the constant multiplier one and take $E$ empty. Thus
$$
             2|E|\le N_k-k,\qquad h_x\le J_k\quad(x\notin E).                \tag{186}
$$
For the second assertion choose a permutation giving vanishing order at most one at the node. By (184) the corresponding relation holds rationally. A highest column $r\ge i+1$ there would give a positive pole of strictly greater order than any other term, since lowering $r$ or raising $i$ loses at least two. Hence the length is at most $i+1\le J_k$. For the single moment with multiplier one even $r=i$ is impossible. The bound therefore holds on the entire orbit outside $E$, justifying the use of $h_x$.

The **previous** test failed. Consequently
$$
                  p-D-2-N_{k-1}< U(k-1)-m-M
                    =\sum_x\left((2h_x-2k+1)_+-s_x\right).                  \tag{187}
$$
If there is no successful $k$, instead use the failure at $b$ with the right side of (187) evaluated at $k=b+1$, and take $E=\{x:h_x>2b+1\}$. This version needs no tuple at $b+1$.

## A cubic bound

Assume $H\ge8$ and (183). Put $b=\lfloor H/2\rfloor$, $q_k=0$, $N_k=k(k+1)/2$ for $k\ge4$. Then (185) has a surplus of one. Also
$$
         N_b\le H(H+2)/8\le (H+3)^3/108\le p-D-2\le g-3 .
$$
For the middle inequality use $2(H+3)^3-27H(H+2)=(2H-9)H^2+54$. The last bound uses $d>g+1$.

There must be a success through $b$ since $H\le2b+1$ makes $U(b)\le m+M$. At the first such $k$, (186) gives $h_x\le2k-1$ off $E$. Thus the summands in (187) are nonpositive there. On $E$ they are at most $H-2k+1$, which is positive since $k\le b$. Since $N_{k-1}\le k(k-1)/2$ and $|E|\le k(k-1)/4$, we obtain
$$
          p-D-2<\frac{k(k-1)}4(H-2k+3)\le\frac{(H+3)^3}{108}.
$$
The last inequality follows by expanding
$$
 (H+3)^3-27k(k-1)(H-2k+3)
     =(H+3-3k)^2(H+3+6k)+27k(H-2k+3).
$$
This contradicts (183).

## A family with square-root bounds

Let $a\ge1$, $b\ge4$ be integers with $T=(a+3)b\le g-3$. If either comparison fails there is a permutation and Frobenius stable set $E$ of nodes outside the prime field with
$$
 \begin{aligned}
    &2|E|\le(a+2)b\quad\text{or}\quad (2b+1)|E|\le M,\\
    &X=\sum_{x\in E}s_x>p-D-2-T-\frac M{2a}.                                \tag{188}
 \end{aligned}
$$
Here take $N_k=(a+3)k$ and $q_k=\lfloor(2k-1)/(4a)\rfloor$ at $k\ge4$. For (185), write $q=q_k$. Then $(q+1)ak>(2k-1)k/4$ and $(q+1)k\ge q^2$. These bounds give (185) directly, and $J_k\le N_k$ since $2q<k$.

At the first success use (186) for the first bound on $|E|$. Outside $E$ we have $h_x\le2k-1+2q$. Thus
$$
                 (2h_x-2k+1)_+\le (1+1/(2a))h_x .
$$
Indeed this follows at once for $h_x\le2k-1$, and otherwise $2a(h_x-2k+1)\le4aq\le2k-1$. On $E$ each summand of (187) is at most $s_x$. Thus (187) yields the second line of (188). If no bound succeeds, the final version of (187) has nonpositive summands off its set $E$, and $(2b+1)|E|\le M$. This proves (188) in both cases.

For $D\le9p/10$ choose $a=12$ and $b=\lceil\sqrt{p/15}\rceil$. We have $b\ge4$ and $T\le\sqrt{15p}+15\le p/25+15\le g-3$ since $p>10000$. Also $M/24\le3p/80$. Hence
$$
                 X>p/10-17-p/25-3p/80>p/50 .
$$
The two bounds for $|E|$ are $7b$ or $p/(2b+1)$, both at most $2\sqrt p$. This gives $H>\sqrt p/100$ and proves assertion 3.

For any fixed $0<\delta<1$, suppose $D\le(1-\delta)p$. Take $a=\lceil1/\delta\rceil$, $b=\lceil\sqrt{p/(a+3)}\rceil$. For sufficiently large $p$ these meet the hypotheses and (188) requires $X>\delta p/2-O_\delta(\sqrt p)$ on $O_\delta(\sqrt p)$ nodes. This proves the fixed-proportion version. In particular, a sequence with $H=o(\sqrt p)$ cannot exhibit failure in this range.

## Consequences and scope

In the symmetry application the two transpositions generate all permutations. A noncuspidal orbit has no actual cusp, so equality after padding implies equality of the original orbits. The same hypotheses imply uniqueness, since the value of $D$ for uniqueness is no larger. If all reductions were standard, the divisor on the standard centers with the given reduction would be rational by symmetry of the pair. Uniqueness would identify the point with a standard point. Outside the pair the conclusions about the degree and automorphisms now follow from the [free permutation action](orbit-lift.md#consequences-for-the-point-field).

[FirstCut.lean](FirstCut.lean) checks the dimension surplus, the cap and excess inequalities, the cubic estimate, the second dimension and mass estimates and the numerical bounds for $9p/10$. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/FirstCut.lean` from `notes/uniform-fermat/lean`. The linear algebra existence argument and pole comparisons also use the lemmas in [Concentration.lean](Concentration.lean). The manuscript arguments relating these calculations to the arithmetic, the construction of the relations and the geometric conclusions are outside Lean.
