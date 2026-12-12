# The first irregular exponent

**Computer-assisted proof draft.** On $X^{37}+Y^{37}+Z^{37}=0$ the proposed least degree of a non-torsion point is **30**. The [specialization argument](../cyclotomic-reduction/irregular-symmetry.md) already handles a point with any nonstandard reduction. Here we treat the five standard disks. The new issue is that a primitive global class can become divisible locally. The standard sixth-root pair detects the exceptional class and bounds this increase in depth.

Write $p=37$, $P=36$, $g=18$, $K=\mathbb Q(\zeta_p)$, $F=K_w$ for the unique place over $p$. Fix one of the wild cyclic quotients $H_r$ of the [logarithm calculation](README.md), excluding $r=1,18,35$. This leaves 30 quotients. We use the local constructions of that calculation and [the two-step descent](six.md), with the changes in global arithmetic below. In particular we do **not** assume injectivity of localization in first descent.

## Where a jump can start

Write $\mathcal M$ and $M$ for the pro-$p$ completions of $A_r(K)$ and $A_r(F)$. Remove their $p$-power torsion to obtain free modules over $\mathcal O_F$, with the completed action of the deck transformation. Denote their depth filtrations by $F_j$ and $L_j$ respectively, with $F_j$ defined by divisibility by $\pi^j$ in the global free module and $L_j$ by the same divisibility in the local free module. We also write $L_j$ for its preimage in the global free module. All applications below to invariant classes use $\Delta=\operatorname{Gal}(K/\mathbb Q)$.

Here are the global inputs and their consequences.

1. The only irregular index is 32, directly by Bernoulli arithmetic. By [Hart–Harvey–Ong, introduction (2) and (3)](https://arxiv.org/pdf/1605.02398#page=1) and [Herbrand's theorem](https://math.berkeley.edu/~ribet/Articles/invent_34.pdf), the $p$-part of the class group has order $p$ and character $\chi^5$, since $37-32=5$.
2. Use the first Kummer injection on $\mathcal M/\pi\mathcal M$ given by $1-t$. The local map uses the same evaluation and is injective on $M/\pi M$. These are the usual cyclic Jacobian descent maps with $x=1-t$ and twist one in [Shu, ``4.1–4.4](https://arxiv.org/pdf/1809.09285). Global classes are virtual units away from $p$ by good reduction. At $p$ the image consists of units by Shu's Theorem 4.8. A global class in the kernel of localization defines an everywhere unramified Kummer extension, since it is locally trivial at $p$ and all other valuations are multiples of $p$. Unramified class field theory gives at most one such independent class. Its character must be $\chi^{1-5}=\chi^{32}$ by the Kummer pairing with the class group and values in $\mu_p$.
3. The global $p$-power torsion is the third kernel by [Tzermias, Theorem 1](https://doi.org/10.1023/A:1002461930939). The third kernel is cyclic over the cyclotomic ring and its top quotient has character $\chi^{-2}$. A generator is primitive globally, hence locally by (2), since $-2$ is not 32 modulo 36. A larger local torsion module would make it locally divisible. Therefore the local and global torsion submodules agree. Their common image in the first quotients is a nonzero line. Consequently the localization kernel on the **free** first quotients still has dimension at most one and character 32 if nonzero. Indeed one may subtract a global torsion class whenever an image lies on the local torsion line.
4. The global free first quotient has none of the characters $1,\chi,\chi^{-1}$. In the first descent, the valuation at $p$ is zero modulo $p$. Outside the class-group character 5 the remaining classes are represented by global units. Their trivial character is absent by the norm to $\mathbb Q$, and the only odd character is the root-of-unity character $\chi$. This too is excluded because $\zeta_p$ is outside the local image in Theorem 4.8 of Shu (also the proof of Theorem 4.11). These exclusions pass to the free first quotient by semisimplicity under $\Delta$.

For an invariant nonzero class of global depth $j$, division by $\pi^j$ therefore gives a primitive class of character $\chi^{-j}$, and $j$ avoids $-1,0,1$ modulo 36. If the local depth is greater than $j$ (including a zero local image), then $j\equiv4\bmod36$ by (2)–(3). In particular a class in $F_5\cap L_6$ fixed by $\Delta$ must lie in $F_6$.

## Measuring the exceptional direction

Use $\kappa_2$ from [the second descent](six.md#a-two-step-descent-on-small-disks). It vanishes globally on characters $\chi^{-2}$ and $\chi^{-6}$ of the input. Indeed the output has odd character $\chi^{-3}$ or $\chi^{-7}$, neither the class-group character 5 nor the root-of-unity character. Away from $p$ the evaluations are virtual units as in the regular proof. At $p$ the valuation component is trivial by character. This also proves vanishing on the $\chi^{-2}$ part of the local torsion, since that torsion is global.

For any invariant local class in $L_6$, divide by $\pi^6$ in the free quotient and lift in character $\chi^{-6}$, which has no torsion. Define $\Psi$ to be the coefficient of $\pi^{P-7}$ in the projected log of its $\kappa_2$ evaluation. More precisely use the unit representative, take the $\chi^{-7}$ component of its logarithm, divide by $\pi^{P-7}$ and reduce. This is an additive map to $\mathbb F_{37}$. It kills $L_8$ by $\kappa_2(\pi^2 M)=0$, and kills the image of invariant classes in $F_6$ by global vanishing.

The [small-disk proof](six.md#a-two-step-descent-on-small-disks) works with $k=2,6$ here. Take the antisymmetric endpoints for $j=2,3,6,7$ and use the same lift and extension. The inequality $3(g-k-1)>P-k-1$ holds for both $k$. Thus the local coefficient on $Y_k,\pi Y_{k+1}$ is given by the same two scalars $\alpha,\beta$ with $\beta\ne0$. At $k=2$ the possible torsion ambiguity contributes zero by the preceding paragraph. Local calculations up to this point require no regularity.

Use the deep local class of [equation (7)](six.md#a-local-class-at-depth-at-least-g-1) with normalized digit $D$, $D_2=1$. Its depth is at least 17. Its first three coordinates vanish by the calculation. Divide it locally by $\pi^2$ and evaluate $\kappa_2$. The result vanishes since the quotient has depth at least 15 and the torsion ambiguity is killed. Hence
$$
 \alpha+\beta D_3=0 . \tag{8}
$$
For clarity, the digit calculation here applies to a class with integral log even without first multiplying by $p$. In the logarithm basis the coefficient at $-1$ is divisible by $p$ since that coordinate vanishes. Thus the $-1$ term belongs to the span of $B_{-1}$ itself, of depth $P-1$. All other terms with vanishing digit gain at least $P$ in depth. The leading scalars on $B_2,B_3$ are equal by the antisymmetric construction.

Now write $w$ for the digit of the standard pair class $G$ from [the analytic disk calculation](fourth.md), and $v=w-w_2D$. At each of the 30 factors the finite calculation gives
$$
 v_{-1}=\cdots=v_5=0,\qquad v_6\ne0,\qquad v_7-D_3v_6\ne0 .
$$
For instance at $r=2$ the triple $(D_3,v_6,v_7)$ in the program's normalization is $(15,9,26)$ and the discrepancy is $2\bmod37$. Subtracting the corresponding multiple of the deep class has no effect through depth seven. The same basis computation as for (8) gives **local depth six** for $G$ and
$$
 \Psi(G)\ \sim\ \alpha v_6+\beta v_7
  =\beta(v_7-D_3 v_6)\ne0 ,
$$
where $\sim$ allows the common nonzero normalization of the two coordinates. Thus $G$ is not globally in $F_6$. Its global depth must be four, since that is the only possible start of a jump below six.

## Bounding every jump

Suppose now that an invariant class $x$ has global depth four and lies in $L_8$. Modulo $F_5$ both $x$ and $G$ give nonzero vectors in the one-dimensional localization kernel after division by $\pi^4$. Hence $G-a x\in F_5$ for some integer $a$. This difference belongs to $L_6$, so lies in $F_6$ by the no-jump statement at depth five. Then $\Psi(G-a x)=0$ and $\Psi(x)=0$, a contradiction.

For a jump starting at global depth $36n+4$ divide globally by $p^n$ in the free module, preserving invariance. The preceding argument shows that the local depth is at most $36n+7$. In particular localization has no kernel on the invariant free completion on these factors. More importantly, **local depths still avoid $-1,0,1$ modulo 36**. This is exactly the input needed by the three-coordinate calculation. [Lean verification of the filtered-group and scalar implications](DepthJump.lean)

## The degree

The original three-row blocks for these 30 factors give a $90\times80$ matrix of rank 80 through degree 29. For the large cusp the intervals $19$–$24$ and $25$–$29$ give ranks 60 and 76, dropping to 54 and 71 on deletion. Hence a divisor supported on the standard disks is supported on the standard points, by [the first-digit proof](README.md#the-finite-rank-certificates). The only nonstandard residue orbit has size 30 by [irregular symmetry](../cyclotomic-reduction/irregular-symmetry.md). The characteristic-zero distinguished line attains degree 30.

Run `python irregular37.py` with python-flint for the irregular index, symmetry, all 30 discrepancies and the matrix tests. From the pinned Lean project run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/DepthJump.lean` and use [the checks for the analytic and second-descent calculations](six.md). Neither the geometric proof nor the finite computation has been fully formalized. The bounds here use a particular nonvanishing at 37 and do not establish the same depth conclusion for arbitrary irregular exponents.
