# Homogeneous relations at the exponent prime

**Research draft.** The higher relations from [division on the plane Jacobian](plane.md) can be strengthened by acting in degree one full period higher and dividing once more. Let $p\ge11$ be regular, $P=p-1=2g$. Use the binomial moments of a rational logarithm digit as in (63), and put $S=1-u+u^2$, $J=u(1-u)$. For every odd $3\le j\le g-3$ there are polynomials $H_{jl}$, **common to all such digits**, satisfying
$$
 W_{-j}(u)=\sum_{2\le l<j,\ l\ {\rm even}} H_{jl}(u) W_{-l}(u),
 \qquad H_{jl}\in{\rm span}\{ S^r J^b:2r+3b=j-l,\ r,b\ge0\}.                \tag{81}
$$
This holds on all $p-2$ arguments. The [center count and interpolation argument](cusp-jets.md#longer-homogeneous-relations) extends the range to every odd $j\le p-5-B$, where $B=O(p^{2/3})$ is the number of torus roots of $\ell$ in the prime field. In particular $W_{-3}=0$ and $W_{-5}$ is a fixed multiple of $J W_{-2}$. An independent [calculation](bernoulli.md) gives the latter multiple explicitly.

At nonsplit primes the argument below forces **even** first indices in each occupied residue class modulo three for a vector supported entirely on the sixth-root pair. This gives a uniform restriction even where the series test (70) has not been evaluated. It does not exclude all even indices. The division and arithmetic steps need independent review.

## Removing the additive term

Fix $N=P-1-j$. The logarithms at the given levels can first be divided down to level $p$ as in [the plane calculation](plane.md#the-tests). For any function $L$ of $u$ interpolate a polynomial of degree at most $p-3$. Apply the homogeneous polynomial of degree $N+P$ representing
$$
                    (a+b)^{N+P}L(a/(a+b))
$$
in the two deck differences. Project to character $N$ and divide the logarithm by $p^2$, with a further minus sign. Its level is at least $\pi^N$ and the digit at that level is
$$
                   (a+b)^N L(u) z_{ab}.
$$
Indeed the original log was $p$ times an integral vector, the deck differences begin with $a\pi,b\pi$, and $\pi^P=-p$. Also $(a+b)^P=1$ on the indices in question.

Do this simultaneously for a basis of the space of rational digits, with an independent function $L$ for each basis element. Add the targets **before** requiring local divisibility. Whenever the resulting digit annihilates (67), the exact local logarithm is realized by [the interpolation argument](plane.md#the-interpolation-space). The difference after multiplication back by $p^2$ is local torsion, hence global by [division and detection](plane.md#division-and-detection). Subtract it and use detection twice to realize the specified division point globally. Thus the odd unit test applies to the sum. In particular (69), summed over basis digits, holds whenever the corresponding sums in (68) vanish.

The functions $L$ are now arbitrary. By the annihilator identity, $(1-u)W_{-j}$ on pairs of a basis digit and a parameter lies in the span of the vectors
$$
            u(1-u) B_t(u) W_{1-j+t}(u),\qquad
                       0\le t\le j,\quad \deg B_t\le t .
$$
No complement of a proper space of test functions is needed. Divide by $1-u$, remove the three zero moments and substitute the earlier odd relations successively. This gives common polynomial coefficients of degree at most $j-l$ on even moments $W_{-l}$. Linearity gives the result for every rational digit before symmetrization.

## Permutations

Write $c=p-a-b$ and index the digits by triples with positive entries summing to $p$. Use homogeneous parameters $(x_1,x_2,x_3)$ with sum zero and nonzero entries. Define
$$
   \mathcal W_l(z;x)=
      \sum_{(a,b,c)=v x} v^{1-l}\frac{(-1)^{c+1}z_{ab}}{a!\,b!\,c!} ,
$$
where the condition is over the residue field. At $x=(u,1-u,-1)$ this equals $W_{-l}$ by
$\binom{a+b}a=(-1)^c c/(a!b!c!)$. In particular the degree of homogeneity is $l-1$.

The space of rational digits is stable under permutations. In the signed coordinates $(-1)^c z_{ab}$ the action just permutes triples up to the sign of the permutation. This follows for a cycle from [the two chart factors](README.md#a-single-system-for-all-conjugates), and for a transposition from $x^{p-1}dx+y^{p-1}dy=0$ on the curve in the affine chart. Hence homogenizing the common coefficients to degrees $j-l$ and averaging over the six permutations gives symmetric homogeneous coefficients. Every symmetric polynomial on the sum-zero plane has a symmetric lift by averaging. The elementary symmetric polynomials restrict to $0,-S,-J$ on the chosen section, proving (81).

## Parity at either end

Assume $p\equiv5\bmod6$, $2h\le p-6$, and take a rational digit represented by the two sets of sixth-root columns with $0\le i<h$. Work with $Z=(u-w')/(u-w)$ as in [the extreme-coefficient argument](obstruction.md). Write $D_{i,l}$ for the first column of index $i$ in the row $t=-l$ divided by $(Z-1)(1-Z)^{-l}$, with the reflected column denoted by $D'_{i,l}$. By (72) when $i\ge l$ their powers have the form
$$
                i+k,\qquad l-1-i-k,\qquad
               0\le k\le i-l,\quad k\equiv i-l\bmod3 .
$$
Here $k=0$ occurs only for $i=l$. For $i<l$ the first column is polynomial supported between $i$ and $l-1$ and the other between $0$ and $l-1-i$. Indeed $B_{i-l}(w;u)$ has degree at most $l-i-1$ by [the polynomial primitive](primitive.md#the-polynomial-primitive), so substitution after normalization clears its denominator. At $l=i+1$ both columns vanish.

The first column always has powers congruent to $2i-l$ and the reflected one to $2l-1-2i$ modulo three, before taking representatives modulo $p+1$. To check the low case as well, set $\rho=-w'$. The cycle $(a,b,c)\mapsto(b,c,a)$ changes $u$ to $(u-1)/u$, $Z$ to $\rho Z$ and $a+b$ by a factor $-u$. After the signed permutation, the weight $w^a(w')^b$ gains a factor $-w$ since $w^p=w'$. Each factor $a+w'c$ gains the same factor $-w$. Also $(\rho Z-1)/(Z-1)=wu$. Thus the normalized first column gains $\rho^{2i-l}$. This is a polynomial identity for the low columns since their degree is below $p-2$ and it holds on every allowed parameter. Reflection gives the other weight.

By the first steps of [the extreme-coefficient argument](obstruction.md#removing-the-excluded-parameters), all indices below four have zero coefficient. If there are surviving first-side coefficients in a fixed class modulo three, let $s$ be the least such index. There is a matching block on the reflected side with greatest index $R$, and
$$
                     s+3\le p-2R
$$
by the $t=1$ comparison there. The indices on this reflected side are congruent to $2s-2$ modulo three. The same discussion applies upon swapping the two sides.

Suppose $s$ is odd. We can take $j=s$ in (81) since $s<h\le g-3$. Normalize the equation by the row factor for $-j$. Every multiplier of $D_{i,l}$ or $D'_{i,l}$ is now a linear combination of
$$
                     (-3Z)^r(1-Z^3)^b,\qquad 2r+3b=j-l ,
$$
because $(1-Z)^2 S=-3Z$ and $(1-Z)^3 J=1-Z^3$. Denote any shift in exponent by $t$ so $0\le t\le j-l$ and $t\equiv r\bmod3$. For the left side take $l=j$ and shift zero.

Read the resulting Laurent polynomial in representatives $0,\ldots,p$. Its coefficients have period three since it vanishes off the three excluded arguments. Compare **positions $j-3$ and $j$**.

* A first-side power wrapping past $p$ lands below $j-3$, since it is at most $2(h-1)+j-2l$ before wrapping and $2(h-1)\le p-9$. Low polynomial powers do not wrap. For unwrapped powers the class modulo three is $2i-j$, so only $i\equiv s\bmod3$ can occur at the test positions. These indices are at least $s=j$. The only contribution is the nonzero leading entry at $j$ for $i=l=j$ on the left side.
* Reflected powers which are already nonnegative are at most $j-1-i<j-3$. For negative powers add $p+1$. They come from $i\ge l$, and their new class modulo three is $p-2i-j$. Thus only the matching reflected block can occur. Its powers after the shift and the addition are at least $p-2R+2l>j$.

This contradicts periodicity. Hence the least occupied index **in every block on either side is even**.

## A necessary value in the next odd equation

For the least index $s$ across both sides, the same comparison has a further consequence. The indices four and five vanish by (70) since the two entries at $t=-3$ use the leading terms of $G$ and $G^2$. Thus $s\ge6$. Assume $s+3\le g-3$. This holds for $p\ge47$ since $3s\le p-3$ by the opposite block bound. Put the side attaining $s$ first.

Use (81) with $j=s+3$ and compare positions $s-3,s$. The wrapped direct terms lie below $s-3$ as before. The nonnegative reflected terms are now at most $j-1-s=2$. For negative terms the global maximum reflected index $R_0$ satisfies $s+3\le p-2R_0$ by applying the opposite block bound to its own matching block. Hence none reach these positions after adding $p+1$.

On the first side only $i=s$ can contribute at $s$, and nothing contributes at $s-3$. On the right the only possible term is $l=s$ since $H_{j,s+2}=0$ and smaller $l$ have no constant term in $\Phi_{s-l}$. The common factor $(u-w')^s$ in (24) has a zero of order $s$ at $Z=0$. Comparing coefficients therefore gives
$$
 H_{s+3,s}(w')=B_{-3}(w;w')/B_0(w;w')=d_3(w').
$$
Indeed $B_0(w;w')=-1$ and [the diagonal identity (33)](primitive.md#a-diagonal-identity) gives $B_{-3}(w;w')=-d_3(w')$. Both homogeneous coefficients are multiples of $J$ with $J(w')=1$, so
$$
                         H_{s+3,s}=d_3=-B_{p-3}J/3 .                         \tag{82}
$$
This is necessary for **any** common family in (81). It does not assert uniqueness of that family.

## Checks

Run `python homogeneous.py` with python-flint and assertions enabled. The [script](homogeneous.py) checks the Wilson factor and the two cycle weights termwise. It also compares 32,016 evaluations under rotation at nine primes from 11 to 113, including the low polynomial range. The [Lean file](Homogeneous.lean) checks the period, the two homogeneous substitutions, the high-column residue classes and the exponent bounds including both kinds of wrap. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Homogeneous.lean` from `notes/uniform-fermat/lean`. The descent, the averaging of the common relations and the extraction of (82) are manuscript arguments.
