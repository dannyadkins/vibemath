# Exponent 61 and a search over the field of thirteen elements

**Computer-assisted proof draft.** The proposed minimum is $D(61)=54$. This is an example where the [weighted congruence](residue-test.md) is useful even though it leaves six possible patterns. We combine the congruence with [rigidity and the power classes](permutation-descent.md). The proof uses no global height hypothesis. Independent verification of the geometry and the enumeration remains necessary.

## Reduction to ten vectors

Suppose a closed non-torsion point has degree at most 53. The standard-disk matrix has size $171\times148$ and rank 148. On the intervals 31–42 and 43–53 the ranks drop from 124 to 112 and 163 to 152 respectively. Thus at least one nonstandard block occurs. The cycle and swap tests pass for all 232 nonempty multiplicity patterns. Consequently the divisor consists of all orderings of a rational effective divisor of degree at most eight on the quotient by permutations.

The nonstandard blocks at 61 have sizes $(6,6,12,12,18)$ in the order of [the program](residue_test.py). Their line multiplicities are one. For $r=2$ the sixth equation gives
$$
 11m_1+57m_2+24m_3+13m_4+17m_5=0\bmod61 .
$$
Under the degree bound this leaves exactly
$$
 (0,0,2,1,0),\ (0,1,2,0,1),\ (0,6,1,0,0),\
 (1,0,1,2,0),\ (2,0,0,3,0),\ (4,0,0,0,1).
$$
In particular the first pattern uses only 36 degrees. [Lean](SixtyOne.lean) checks the inclusion in this list. Complete each pattern to degree eight on the quotient by all possible mixtures of the cusp $C$ and sixth-root center $W$. Smaller degrees are covered by padding with $W$, whose factor is $(e-1)^3$.

Take $q=13$. Its order modulo 61 is three and $13^3-1=36\cdot61$. Write $\zeta$ for the chosen primitive 61st root in $\mathbb F_{13^3}$, $\eta_i=\zeta^i+\zeta^{-i}$ and $\ell(u)=\log_\zeta(u^{36})$ for $u\ne0$. For the product of the [cubic factors $H_e$](permutation-descent.md#from-a-full-permutation-orbit-to-power-classes) over the quotient divisor, let $d_i=\ell(H_{\eta_i})$ after normalization over the prime field. Since $d_{13i}=13d_i$, the [predicted ratio digits](power_classes.py) $v_i$ relative to index one give
$$
 d_i=(v_{13i}-v_i)/12
$$
at every nonvanishing index. This uses only a difference and so works even if index one vanishes. For the predictions themselves $v_{13i}=13v_i+v_{13}$ by the substitution action on the real unit representative. The program therefore uses $d_i=v_i+v_{13}/12$ and the following representatives for the orbits under multiplication by $\pm13$.
$$
 1,2,3,4,6,7,8,11,12,16 .
$$
There are ten predicted vectors after padding. A vanishing value discards the corresponding entry of the test.

## Degrees at most four

The [Python calculation](sixty_one.py) uses the [Newton sums](binary.py) on the two charts of the quotient. In elementary symmetric coordinates $(s,B,C')$ of a triple the charts are $s=1$ and $(0,u,u)$ for $u\ne0$. The latter normalization uses scaling by $B/C'$ when both are nonzero. With $s=0$ the other two cases are the centers $C,W$, included separately. Compare conjugates to take one representative of each orbit of exact degree $j$. Form the product of the $j$ conjugate cubics before evaluation.

| $j$ | Places outside the centers | Incomplete vectors |
|---:|---:|---:|
| 1 | 48 | 0 |
| 2 | 52 | 0 |
| 3 | 2,888 | 10 |
| 4 | 6,806 | 0 |

Each incomplete vector lacks one entry. Add vectors, allowing repetitions, propagating every missing entry. The set sizes through degree five, starting at degree zero, are $1,30,517,8958,146424,2042142$. Every partition of eight into parts at most four splits as $3+5$ or $4+4$. Indeed a part of size three or four suffices, and with smaller parts one may accumulate them until reaching three or four. For each possible pair of masks, the program compares the sums on all entries present in both vectors. None agrees with a prediction.

## Degrees five through eight

At most one place of degree $j\ge5$ occurs. Subtract every vector at degree $8-j$ from every prediction and expand any missing digit through all 61 possibilities. A zero of some $H_{\eta_i}$ forces a coordinate to be zero by the Fermat equation. Such triples are of type $(1,-\zeta^a,0)$ and have degree one or three. Thus in this range we need only enumerate triples with all coordinates nonzero. The [C++ calculation](thirteen.cpp) includes repetitions of points of smaller degree as well.

Put $Q=13^j$, $K=\mathbb F_Q$. Choose an ordering of a projective triple over the algebraic closure. The $Q$-power Frobenius permutes the entries up to a common scalar. Absorb this scalar by rescaling the triple, using solvability of a $(Q-1)$st power equation in the algebraic closure. This gives two cases.

**A fixed coordinate.** Scale that coordinate to $-1$, and write $S=x+y$, $t=xy/S^2$ for the others. Both belong to $K^\times$ since $x^{61}+y^{61}=1$. Conversely the two roots of $Z^2-SZ+tS^2$ allow both a split pair and a transposition. With
$$
 H_0=2,\qquad H_1=1,\qquad H_n=H_{n-1}-tH_{n-2}
$$
the condition is $S^{61}H_{61}=1$ and the symmetric coordinates are $(S-1,tS^2-S,-tS^2)$. Test all nonzero $t$ modulo 13-power conjugacy. For $j\ne6$ use $S=H_{61}^E$ for $61E\equiv-1\bmod Q-1$. For $j=6$ use the inverse modulo $(Q-1)/61$, verify the equation and run through all 61 multiples by roots of unity. This works since the image of powering has order $(Q-1)/61$ in that case.

**A 3-cycle.** The triple consists of $x,x^Q,x^{Q^2}$ in $K(\theta)$ with $\theta^3=d$ a noncube of $K$. The projective class of $y=x^{61}$ has trace zero. The trace-zero line is represented by $\theta+t\theta^2$ for $t\in K$ and by $\theta^2$. It suffices to use one representative modulo $t\mapsto\omega t$ and $t\mapsto d^4 t^{13}$ where $\omega=d^{(Q-1)/3}$. These are induced by $Q$-power and 13-power conjugacy since $\theta^{13}=d^4\theta$.

The group $K(\theta)^\times/K^\times$ has order $N=Q^2+Q+1$. If $j=6$ use $x=y^M$ with $61M\equiv1\bmod N$. Otherwise $61$ divides $N$ once and is coprime to $Q-1$. Membership in the image of the 61st power map is equivalent to $\ell(\operatorname{Norm}_{K(\theta)/\mathbb F_{13^3}}(y))=0$, by composing the exponents. Use $61M\equiv1\bmod N/61$ and multiply $y^M$ by all 61 powers of $\zeta$. For $x=a+b\theta+c\theta^2$ the three elementary symmetric coordinates are
$$
 3a,\qquad 3(a^2-dbc),\qquad a^3+db^3+d^2c^3-3dabc .
$$
[Fourth.lean](Fourth.lean) checks these identities. [SixtyOne.lean](SixtyOne.lean) checks the pair recurrence, the pair coordinates and both sets of exponent congruences.

## Arithmetic and checks

Use $K=\mathbb F_{13}[T]/(T^j+aT-2)$ with $a=4,0,3,0$ in order. The program checks $T^Q=T$ and invertibility of $T^{13^h}-T$ for $1\le h<j$, ruling out every proper factor. The cubic uses $d=2$ except at $j=6$, where $d=T$. Its noncube test is performed in $K$. Each unreduced product coefficient is at most $8\cdot12^2$ and the reduction uses at most $1+2+13$ times this bound, within the 16-bit lanes. Each ten-digit key is less than $61^{10}<2^{64}$.

When $3\nmid j$, the automorphism of $K(\theta)$ fixing $\theta$ and acting by 13th powers on $K$ generates the extension over the constant cubic field. Its norm thus evaluates the product of conjugate $H_e$ at a fixed $\eta_i$. At $j=6$ embed the constant cubic field by mapping a cube root of 2 to $T^2$ and multiply the six coefficient conjugates at that fixed argument. Each calculation uses the same identification for $\eta_i$ and for $\zeta$. A prefix can be discarded only when it is absent from both the expanded targets and the controls.

| $j$ | Expanded targets | Controls | Pair parameters | Cubic parameters | Total triples tested |
|---:|---:|---:|---:|---:|---:|
| 5 | 93,512 | 28 | 74,268 | 24,758 | 99,644 |
| 6 | 5,050 | 2,718 | 804,894 | 268,280 | 1,084,094 |
| 7 | 296 | 28 | 8,964,084 | 2,988,030 | 11,952,535 |
| 8 | 10 | 6,886 | 101,969,958 | 33,989,988 | 135,952,204 |

The parameter counts precede power testing and lifting. The controls consist of every complete vector of a noncentral place of degree $i\le4$ with $i\mid j$, repeated $j/i$ times. All control vectors are recovered in every degree. None of the targets occurs. Together with the smaller places this rules out the proposed point through degree 53. The residual section on $X+Y+Z=0$ supplies the upper bound 54.

## Reproduction

With python-flint, Clang and assertions enabled, run the following from this directory.

```sh
python -c 'import certificate, permutations; certificate.check(61); permutations.check(61)'
python sixty_one.py
```

The driver builds each degree separately. From `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SixtyOne.lean` and the analogous command for `Fourth.lean`. These Lean files prove the listed algebraic and finite implications. The identification of the local and global tests and their implementation remain outside Lean.
