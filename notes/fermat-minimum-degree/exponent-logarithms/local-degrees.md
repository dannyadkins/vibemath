# A field test through degree $p-2$

**Research draft.** Let $p\ge11$ be regular and let $K$ be a number field of degree $d\le p-2$. Write $f_v$ and $e_v$ for the residue degree and ramification index at each place $v$ above $p$. Give $v$ weight $w_v=e_v f_v=[K_v:\mathbb Q_p]$, and set $D_2=\sum_{2\mid f_v}w_v$ over these places. Use any of the following hypotheses.
$$
  p\equiv1\bmod6,\qquad d+D_2\le p+9,\qquad
            d\le\min((p-1)/2+80,p-6).                                      \tag{175}
$$

**Claim.** A point of $X^p+Y^p+Z^p=0$ over $K$ other than the rational cusps and the standard pair requires at least one of the following.

* Three pairwise disjoint nonempty sets of places above $p$ have the same total weight.
* Two disjoint nonempty sets of places above $p$ have the same total weight, and every place in their union has residue degree divisible by three.

The following consequences hold under (175).

1. If all subset sums of the local degrees are distinct, only the standard points can occur. This includes a single place above $p$.
2. If there are exactly two places, a nonstandard point requires equal local degrees, both residue degrees divisible by three, and $6\mid d$. In particular for $p\equiv1\bmod6$ there is no nonstandard point over **any** field of degree at most $p-2$ having at most two places over $p$ and degree not divisible by six.
3. At either splitting type this last exclusion holds without the bound on $D_2$ when every residue degree is odd, since then $D_2=0$. For example it applies whenever $p$ is totally ramified in $K$.

Here a standard point in the torus is $(w,1-w,-1)$ with $w^2-w+1=0$. A cusp other than the three rational ones requires a primitive $p$th root of unity and has degree $p-1$. The test imposes no Galois hypothesis on $K$. It depends on the earlier arithmetic and local analytic arguments and requires independent review.

## Forcing a nonstandard reduction

Suppose a point over $K$ is outside the stated list. Form the rational divisor of degree $d$ using **all embeddings of $K$**, so that a closed point over a proper subfield occurs with the extension multiplicity. Suppose all its reductions are standard. Let $h$ be the multiplicity at each sixth root, equal by [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md), and let $k=d-2h$ be the total number of cusp reductions. These counts define a rational divisor on the actual standard centers.

If $p\equiv1\bmod6$, or $h\le1$, the [uniqueness lemma](rigidity.md#uniqueness-lemma) identifies the two divisors. Indeed the pair is split in the former case and in the latter the multiplicity outside the prime field is at most one. Also $h\le (p-1)/2$, and if $d=p-2$ then $k$ is odd so a cusp reduction is present. Under the last inequality of (175) use the [standard-center comparison](half-window.md) instead.

It remains to consider $p\equiv5\bmod6$ with $h\ge2$ and $d+D_2\le p+9$. Each place whose reduction is a sixth root has even residue degree. Hence $2h\le D_2$ and $d+2h\le p+9$. We need only treat $p>10000$, since below that bound the [finite classification](ten-thousand.md) and the [simple-root argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree) already force a nonstandard reduction outside the stated list.

Compare with the centers at the [first differing coefficient level](rigidity.md#the-first-differing-digit). Since $k\le p-6$ the [fourth-moment calculation](fourth-lift.md#a-comparison-in-terms-of-the-reductions) applies to each cusp, including any correction terms. The torus calculation uses just $h\le(p-1)/2$. The total cost including growth at infinity for $F_3=W_{-3}$ is bounded by
$$
                    2+k+2(2h-7)_+ <p-2.
$$
For $h=2,3$ use $k\le p-6$. Otherwise the left side is $d+2h-12\le p-3$. Rational vanishing leaves at most three indices at each cusp and each sixth root, with no corrections. Thus $W_{-1}$ has cost at most $3\cdot2+2\cdot3=12$, and then $W_0$ has cost at most four. Descending the pole orders as in the same comparison gives a contradiction. Consequently under any hypothesis in (175) at least one reduction is nonstandard.

## The sets of places

For each $v\mid p$ the $w_v$ embeddings into $\overline{\mathbb Q}_p$ inducing $v$ supply one Frobenius orbit of reductions. Indeed the residue embeddings run through the $f_v$ powers of Frobenius with $e_v$ repetitions. If the reduced projective point has orbit length $h_v$, then $h_v\mid f_v$ and the multiplicity on each member is $w_v/h_v$. This remains true when the coordinates generate a proper subfield of $K$.

By symmetry the multiset contains a complete joint orbit of a nonstandard reduction under coordinate permutations and Frobenius, with constant multiplicity. The three equal-coordinate nodes, if present, are in the prime field and provide three singleton Frobenius orbits. In every other case the action by permutations is free. Let $f$ be the number of permutation orbits in this joint orbit. Equivalently $f$ is the degree of the corresponding root of the [invariant polynomial](moments.md#one-variable-for-each-geometric-orbit) $T_p$.

Frobenius to the power $f$ preserves one free six-point orbit and commutes with the $S_3$ action. Identifying that orbit with the group under left multiplication, this power acts by right multiplication by one element. Write $a=1,2,3$ for its order. All Frobenius cycles in the joint orbit have length $af$, since any return must first traverse the $f$ permutation orbits. Thus the possibilities are

| $a$ | Number of Frobenius cycles | Length of each |
|---:|---:|---:|
| 1 | 6 | $f$ |
| 2 | 3 | $2f$ |
| 3 | 2 | $3f$ |

Group the places by their Frobenius cycle. The groups are disjoint, nonempty and have the same total weight, namely the length times the common multiplicity. Every residue degree in a group is divisible by the cycle length. This proves the alternatives, with the extra divisibility shown in the table. With just two places only the last row is possible, each group is a singleton and the two equal weights are divisible by three. This proves the consequences.

[LocalDegrees.lean](LocalDegrees.lean) checks the weight sums and two-place deductions, the numerical cycle counts, parity and pole budgets. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/LocalDegrees.lean` from `notes/uniform-fermat/lean`. The arithmetic inputs, interpretation of places, Frobenius action and geometry remain outside Lean. The test leaves fields with the indicated local degree patterns open.
