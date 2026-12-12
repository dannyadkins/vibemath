# How many reductions can carry a failure of symmetry?

**Research draft.** Write $p=2g+1$ with $p\ge11$ regular. On the Fermat curve $X^p+Y^p+Z^p=0$ let $D$ be the Galois orbit of a noncuspidal point of degree $d\le 13p/20$. In the chart $(x,1-x,-1)$ in reduction, write $s_x$ for the number of conjugates specializing to $x$, including multiplicities. The reduction is taken at one fixed embedding into $\overline{\mathbb Q}_p$.

**Claim.** If the Galois orbit does not contain all coordinate permutations of the point, then there is a set $E$ of reductions **outside** $\mathbb F_p$, stable under permutations and Frobenius, such that
$$
                   |E|\le7\sqrt p/12,\qquad
                   \sum_{x\in E}s_x>3p/100.                                  \tag{168}
$$
In addition the maximum multiplicity outside the prime field is greater than $\sqrt p/7$. For $d\le5p/8$ the lower bounds on the sum and maximum improve to $p/10$ and $\sqrt p/4$, respectively. At $p\equiv5\bmod 6$ the nonrational sixth roots are allowed in $E$.

This gives permutation symmetry throughout this degree range whenever every reduction outside the prime field has multiplicity at most $\sqrt p/7$. It also suffices that every occupied joint orbit outside the prime field have more than $7\sqrt p/12$ elements. For instance at a split prime $p\equiv1\bmod6$ the latter holds if every irreducible factor of the [orbit polynomial](moments.md#one-variable-for-each-geometric-orbit) $T_p$ has degree $>7\sqrt p/72$. In fact each nonprime-field node in this case has six distinct permutations, and distinct conjugates of its invariant give disjoint six-element orbits.

With either hypothesis, outside the standard pair the degree is divisible by six and the point field has a subgroup of automorphisms isomorphic to $S_3$, by the [free action argument](orbit-lift.md#consequences-for-the-point-field). This does not rule out small invariant orbits or settle the general minimum. The proof uses the arithmetic, analytic and geometric inputs of the earlier notes. It needs independent review.

## A test with a variable cutoff

For $p<10000$ the assertion follows from the [finite classification](ten-thousand.md). Below we work with $p>10000$, $d\le p-6$, and an integer $b\ge2$ with $9b-8\le g-3$. For the moment we do not need $d\le13p/20$.

Write $A\ge B\ge C$ for the three cusp counts and $K=A+B+C$. Use $m$ for the number of torus reductions in $\mathbb F_p$ counted with multiplicity and $M$ for the corresponding number outside $\mathbb F_p$, so $d=K+m+M$. In sums below $x$ runs over the occupied torus nodes outside the prime field. Put
$$
                  \Delta=2d-p,\qquad
                  L(t)=m+\sum_x\min(2s_x,4t+1).
$$
We prove that failure of symmetry requires a permutation and Frobenius stable subset $E$ of these nodes such that, for $n=|E|$ and $X=\sum_{x\in E}s_x$,
$$
 \begin{split}
     &2n\le7b-8\quad\text{or}\quad (4b+1)n\le\Delta+9b-6,\\
     &4X>8p-12d+4m-45b+10.                                                   \tag{169}
 \end{split}
$$

Use the [padded permutation comparisons](half-window.md#the-two-comparisons). The torus multiplicities are permutation invariant by [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md), in particular at most $g$. Each failed comparison gives a rational logarithm digit at the first differing level. As before put $F_i=W_{-i}$ and use its rational expression in $u$. The $F_3$ samples vanish. For an upper bound $T$ on the total torus cost for $F_3$ we will prescribe individual costs stable under permutations and Frobenius and valid for the comparisons used below. The costs include any omitted arguments.

## Two comparisons in order

Let $\tau$ exchange the second and third cusps, and $\sigma$ exchange the first and second. Put the largest at infinity and the others at $0,1$. We use a family of sampled zeros $R=\sum_{i=k}^N Q_i F_i$ with $Q_i$ homogeneous of degree $N-i$ on the plane of triples summing to zero. Evaluate forms at $(u,1-u,-1)$. The linear space of allowed tuples $(Q_i)$ is stable under swapping the first two variables, representing $u\mapsto1-u$. We use $N=k=3$ for the original zero moment, and another family below. Suppose the common torus cost is bounded by $U$, the degree allowance at infinity is $N-1$ and each cusp of padded size $z$ costs at most $(z-k)_+$ beyond this allowance, where $v_+=\max(v,0)$. Use individual torus costs stable under permutations, including any omitted arguments.

Under the inequality
$$
                         2U+3K+2N+4\le2p                                     \tag{170}
$$
we have the following two implications.

1. If the comparison for $\tau$ fails, every such $R$ for its first difference vanishes identically as a rational function.
2. If $\tau D=D$ and the comparison for $\sigma$ fails, every such $R$ for this second comparison vanishes identically too.

Indeed for $\tau$ the sum of the padded cusp costs is at most $A+2B\le3K/2$. The total cost including the allowance is strictly below $p-2$ by (170). For $\sigma$ we have $B=C$. Put $a=(A-k)_+$, $c=(C-k)_+$. Take the sum and difference of the tuple with its reflection. It suffices to treat each resulting tuple, so write $Q_i(1-u)=\varepsilon Q_i(u)$ with a common sign $\varepsilon$.

If $R\ne0$, apply the [reflection argument (161)](half-window.md#the-reflected-cusp) with growth $a+N-1$ at infinity, using the prescribed finite torus denominator of degree $U$. With its notation the numerator after removing $(u^p-u)/(u(u-1))$ has degree at most
$$
                          q=N+1-p+2a+c+U.
$$
The growth of $R(u)+\varepsilon R(1-u)$ is at most $c+N-1$. Indeed after taking out each $Q_i(u)$ the sum uses $F_i(u)+F_i(1-u)$. At the infinite cusp this removes the $\tau$-invariant cluster of $D$ by the signed permutation rule, leaving the two smaller clusters plus centers, exactly as for $F_3$. This local identity is polynomial since the multiplied cusp contributions have degree at most $K+N-1<p-2$ by (170). The lower-level detection of a difference of the two smaller clusters only uses their ordinary cusp coefficients and the correction bound, independently of the chosen moments.

As in (161) we obtain a sum with factors $(1-u)^{a-c},u^{a-c}$ of degree at most $q$. But (170) and $a+c\le K$ give $2q+2+c\le a$ and $a+q<p$. Homogenizing in degree $a-c+q$ gives the same contradiction by binary form independence. This proves both implications.

For the single moment $F_3$, rational vanishing contradicts a first difference by [the lower moments](fourth-lift.md#a-comparison-in-terms-of-the-reductions). Its torus cost is at most $2(d-K)-L(1)$. Thus if $2L(1)\ge 2\Delta-K+10$, (170) first proves $\tau D=D$ and then $\sigma D=D$. Assume henceforth that $2L(1)<2\Delta-K+10$.

## Removing the low moments

Suppose there is a first $2\le t\le b$ for which
$$
                         2L(t)\ge 2\Delta-K+18t-12.                            \tag{171}
$$
Put $N=9t-8$. We use the [homogeneous equations (81)](homogeneous.md) with odd $2t+1\le j\le5t-2$. Multiply each by an arbitrary binary form of degree $N-j$ and add. Use the binary forms on the plane $x_1+x_2+x_3=0$, evaluated at $(u,1-u,-1)$. We can arrange for the coefficients of $F_2,F_4,\ldots,F_{2t-2}$ to vanish identically, while keeping at least one nonzero multiplier. The reason for allowing $N$ to be larger than every $j$ is that longer multipliers let us control the first nonzero index while still solving a homogeneous system. Write $r=\lfloor(3t-1)/2\rfloor$ for the number of odd equations. The number of free coefficients is
$$
              \sum_{i=t}^{t+r-1}(N-2i)=r(7t-7-r).
$$
The number of linear conditions is at most
$$
                  \sum_{i=1}^{t-1}(N-2i+1)=(t-1)(8t-7).
$$
Four times the surplus is $t^2+2t-4$ for even $t$ and $t^2+10t-15$ for odd $t$, both positive. Each odd moment occurs only on the left side of its own equation. We obtain a nontrivial relation, valid at all the sample arguments,
$$
               \sum_{i=2t}^{5t-2} Q_i F_i=0,\qquad \deg_{\rm hom}Q_i=N-i.           \tag{172}
$$
The $Q_i$ can be taken over the prime field. Because the coefficients in (81) are symmetric forms, permuting the three variables in the $Q_i$ alone gives another such relation. Indeed it is produced by permuting the original multipliers. No change in the digit is required.

As for [(158)](half-window.md#a-shorter-pole-at-each-nonstandard-node), the allowance at infinity is $N-1$. At a cusp of padded size $a$ the cost beyond this is at most $(a-2t)_+$, where $z_+=\max(z,0)$. At a prime-field torus node of size $s$ the cost including omissions is at most $s$. Outside the prime field the cost is at most $(2s-4t-1)_+= 2s-\min(2s,4t+1)$. These estimates use only $i\le N\le g-3$, the [primitive (31)](primitive.md#the-polynomial-primitive), the [pole recursion (23)](poles.md#the-five-sets-of-columns) and the strict [cusp correction bound](fourth-lift.md#a-comparison-in-terms-of-the-reductions). Thus we may use $U=2(d-K)-L(t)$. Equation (171) gives exactly (170) with this $U$.

Call a failed comparison relevant if it is the one for $\tau$, or the one for $\sigma$ when $\tau D=D$. There is at least one relevant comparison if symmetry fails. By the preceding argument (172) holds as a rational identity in every relevant comparison, for every permuted choice of the multipliers.

## Counting double roots

Let $i_0$ be the smallest index with nonzero $Q_{i_0}$. Define $E$ to consist of those $x$ at which $Q_{i_0}$ and all its permuted forms vanish to order at least two. This is permutation and Frobenius stable, with
$$
                         2n\le N-i_0\le7t-8.
$$
If $x\notin E$, choose the permutation so that the vanishing order at $x$ is at most one. If the highest surviving column index at this node were $r\ge i_0+1$, then its term with $F_{i_0}$ would have positive pole order at least $2(r-i_0)$. Every other term has strictly smaller order, since lowering $r$ or raising $i_0$ by one loses two. Here the leading coefficient in (23) is nonzero since $x^p\ne x$ and $r\le g-1$. This contradicts the rational identity. Therefore the effective length is at most $i_0+1\le5t-1$ outside $E$ in every relevant comparison.

At $x\notin E$ use the following cost for $F_3$,
$$
                 (2\min(s_x,5t-1)-7)_+\le \tfrac52\min(2s_x,4(t-1)+1).
$$
Indeed the left side is at most $2s_x$ and at most $10t-9$. At $x\in E$ use $2s_x$ and at prime-field nodes use their original $(s-6)_+$, including omissions. The sum $T$ of these costs satisfies
$$
           T\le m+2X+\tfrac52(L-m),\qquad 2L\le2\Delta-K+18b-12,              \tag{173}
$$
using $L=L(t-1)$. The last inequality follows by minimality, using $2L(1)<2\Delta-K+10$ when $t=2$.

If no $t$ satisfies (171), take $L=L(b)$ and $E=\{x:s_x>2b\}$. Then $(4b+1)n\le L\le\Delta+9b-6$. Use the original costs everywhere. Outside $E$ the contribution from the nonprime-field nodes is at most $L-m$, proving (173) also in this case.

## Returning to the fourth moment

Apply (170) again with $N=k=3$ and $U=T$ to the relevant comparison. Since $F_3$ cannot vanish identically, we must have $2T+3K>2p-10$. Thus
$$
        2p-10<2T+3K\le 4X+5L-3m+3K
                \le4X+5(2d-p)+K/2-3m+45b-30.
$$
Moreover $T\le m+2M=2(d-K)-m$ by the original costs, giving $K<4d-2p-2m+10$. Substitution gives a slightly stronger bound than (169), and we keep the stated constants.

## Specializing the cutoff

For $3d\le2p$ take $b=\lfloor\sqrt p/6\rfloor+1$. Then $b\ge17$ and
$$
            600(b-1)\le p,\qquad 36(b-1)^2\le p<36b^2.
$$
For the first inequality use $p>10000$ for $b=17$ and the second inequality for $b\ge18$. In particular $9b-8\le g-3$.

In either case of (169) we have $2n\le7(b-1)$. In the second case use $4bn\le p/3+9b-6<12b^2+9b$ and $b\ge17$. Therefore $12n\le7\sqrt p$. For $20d\le13p$,
$$
       4X>p/5-45b+10\ge3p/25
$$
by the first bound on $p$ and $b\ge17$. This proves (168). For $8d\le5p$ the same calculation gives $4X>p/2-45b+10\ge 2p/5$.

## Using the largest multiplicity

Let $s$ be the maximum multiplicity outside the prime field, zero if there are no such reductions. For $d\le13p/20$ failure requires
$$
                        16p-24d<14s^2+27s+25.                               \tag{174}
$$
Indeed if $s\le3$ we can take $T=m$ and (170) with $N=3$ applies since $2m+3K+10\le3d+10\le2p$. If $9s>p$ then (174) is automatic for $p>10000$. Otherwise take $b=\lceil s/2\rceil$, so $9b-8\le g-3$. In the no-crossing case $E=\{x:s_x>2b\}$ is empty. Thus in either case $2n\le7b-8$ and $4n\le7s-9$. Since $X\le ns$, (169) gives
$$
             8p-12d<4X+45b-10\le (7s-9)s+45(s+1)/2-10,
$$
as asserted. Now $16p-24d\ge2p/5$ and $p>10000$ exclude $s\le\sqrt p/7$ in (174). For $8d\le5p$ we have $16p-24d\ge p$, excluding $s\le\sqrt p/4$.

[Concentration.lean](Concentration.lean) checks the dimension comparison and existence of a nonzero vector for an arbitrary linear map of the resulting sizes, the pole gap, the per-node bound, the reflection inequalities and the numerical deductions. From `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Concentration.lean`. The arithmetic input, construction of the linear map from the equations, rational-function argument and link to the curve remain outside Lean.
