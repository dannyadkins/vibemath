# A rational function construction for any small split auxiliary prime

**Research draft requiring review.** The [symbols at 5 and 7](quadratic.md) use a particular cyclotomic factorization. One can instead eliminate the tame symbols of an exterior product in one rational variable, then compute the local regulator from its differential. This works for every odd prime $q<g$ splitting in $\mathbb Q(\sqrt{-p})$, for the row $m=n=g+1$ with $p=2g+1\equiv3\bmod4$ under the hypotheses of (96). It does not require factoring the polynomial $(1-X)^q-1+X^q$.

## A rational boundary

Let $z=u+u^{-1}$ be indeterminate and
$$
                    D_i(z)=2-u^i-u^{-i}\qquad (1\le i\le q).
$$
These polynomials of degree $i$ have leading coefficient $-1$. In additive notation on the multiplicative group, start with
$$
  W=\sum_{i=1}^{q-1} D_q\wedge D_i + 2(q D_1-D_q)\wedge [q] ,
$$
where $[q]$ in this formula denotes the constant function $q$. For $d=q-1,\ldots,2$ do the following simultaneously to the current terms, retaining the original terms.

* For $v D_a\wedge D_b$ with $d\mid a$ add $-v D_d\wedge D_{b\bmod d}$.
* For $v D_a\wedge D_b$ with $d\mid b$ add $v D_d\wedge D_{a\bmod d}$.

Do not apply these rules to the constant wedge. Throughout, $\gcd(a,b)=1$, so there is no zero subscript. Write the result as $W=V+2(qD_1-D_q)\wedge[q]$.

All tame symbols of $W$ are trivial up to sign. At a primitive $q$th root the product of the first $q-1$ polynomials is $q^2$, by the product formula for the cyclotomic differences. At a primitive $d$th root with $d>1$, all $D_a$ with $d\mid a$ have the same order as $D_d$ and all other $D_b$ have value $D_{b\bmod d}$. The orders are two for $d>2$ and one for $d=2$, by the ramification of $u\mapsto z$. Thus each step kills the symbols of order $d$ and leaves larger orders unchanged. At infinity the scalar term has zero net order in its first factor and all polynomial leading coefficients are signs. At $z=2$ use the product formula for tame symbols on the rational line: this is the sole remaining rational place, so its tame symbol is also a sign. The product formula here follows by bilinearity from the leading coefficients and the two expressions for a polynomial resultant.

## Keeping the degrees under control

We recall the reduction in [Milnor's exact sequence for the rational function field](https://faculty.as.virginia.edu/sites/uva-as-faculty/files/Algebraic_KTheory_and_quadratic_forms.pdf#page=8) to track degrees. Work away from two. The boundary $W$ is a sum of Steinberg boundaries $f\wedge(1-f)$ up to a constant wedge. A presentation can be used in which every numerator and denominator of $f,1-f$ has degree **less than $g$**.

Indeed the irreducible factors of the $D_i$ are $z-2,z+2$ when applicable and the real cyclotomic polynomials of orders $3\le d\le q$, of degree $\varphi(d)/2$. Thus the initial maximum factor degree is at most $b=(q-1)/2$. The following descent decreases this maximum, using symbols of degree at most $2b$.

At a current maximum degree $l$, a wedge of distinct monic irreducibles $F,G$ of this degree reduces by the relation at $F/G$ to wedges with $G-F$ of smaller degree. For each $F$ collect all the terms $F\wedge H$ with $H$ a polynomial of degree less than $l$, allowing signs and repetition. The second entries can be multiplied modulo $F$ up to wedges with both factor degrees smaller. In fact, if $H_1H_2=R+CF$ with $\deg R<l$, use the relation at $R/(H_1H_2)$ when $C\ne0$. Its complement is $CF/(H_1H_2)$ with $\deg C<l$. This gives exactly the required replacement. For inverses take the polynomial inverse modulo $F$ and apply the same rule. Triviality of the tame symbol means that the final remainder is one up to sign. This proves the claim by induction. The functions in the relations have numerator and denominator degrees at most $2l$, and $2b=q-1<g$.

## The local computation without the individual symbols

Specialize to $z=\eta=\zeta+\zeta^{-1}$. For a Steinberg presentation as above write $A$ for the sum of symbols $[f]$. The functions and their complements can be evaluated since $\eta$ has degree $g$. Constants drop out in character $m$. The calculation of $[m]\mathcal D(A)$ can use $W$ directly.

Here are the analytic details. Use $z=2+Z(T)$ as in [the real log series](ninth.md#computing-the-analytic-function), with $Z=T+O(T^2)$ integral and $T=\pi^2$ at the point. On the annulus
$$
                         0<v_p(T)<1/(g-1)
$$
any nonzero polynomial in $z$ of degree below $g$ over $\mathbb Q_p$ has one dominant term in powers of $z-2$. Take the least index attaining the minimum coefficient valuation. The other terms of the same valuation have strictly greater index, and an increase of one in coefficient valuation outweighs any decrease of index. Thus each rational argument and its complement are a scalar times a power of $T$ times a unit of the form $1+$ a function of absolute value less than one. They have a fixed residue in the projective line throughout the annulus.

Consequently on this annulus each $\mathcal D(f)$ is a convergent Laurent series with polynomial dependence on $\log T$. For residues zero, one and infinity this follows by the small-argument series, reflection and inversion. For the other residues use expansion on the residue disk by integration of the analytic derivative. The series have coefficients in $\mathbb Q_p$ with the chosen branch. For a sum of symbols the differential is obtained by applying
$$
                 (L,M)\longmapsto (L\,dM-M\,dL)/2
$$
to the logarithms of the two entries of each wedge in $W$. This determines the result up to a constant in $\mathbb Q_p$. Indeed the kernel of differentiation on Laurent series with polynomial dependence on $\log T$ consists of constants, as one sees successively at the highest log power and the residue of $dT/T$. Here one can work directly with the formal log in the disk expansions. At $T=\pi^2$ we have $\log T=0$. A constant does not contribute to $[m]$.

In a term let the two logarithms be $a\log T+L,b\log T+M$ with $L,M$ ordinary power series. After integrating by parts the additional contribution besides the ordinary antisymmetric integral is
$$
           (aM-bL)\log T/2+\int(bL-aM)\,dT/T .
$$
Hence [formula (13)](ninth.md#computing-the-analytic-function) is used bilinearly with the added term
$$
               (aM_t-bL_t)(1/t-1/j),\qquad j=m/2,\quad t=g+j .
$$
The log coefficient bound in that calculation applies termwise to the normalized units. For $D_i$ take $a=1$ and constant term of $D_i/T$ equal to $-i^2$. The scalar $q$ has $a=0$. Use the formula on **all** wedges, including the scalar term. Denote the result by $R$.

On specialization the character-$m$ part of $2(qD_1-D_q)$ is $4(q-\omega(q))C_m$, since $D_i$ is a product of the two opposite cyclotomic differences. The coefficient of $C_m$ is divisible by $p$. Thus the correction (99) for the positive sign must be applied four times. We have proved
$$
              \mathcal R_m(\langle m\rangle V)
                      = R+4\frac{2\delta B}{h m A g!} \pmod p,                \tag{101}
$$
using a [norm witness and residue digit](quadratic.md#computing-the-residue-and-the-lift) as in (100). In particular the sign of the correction matters. The coordinates of $D_i$ for the global matrix are one on the valuation component and $i^s$ at each positive even $s<P$.

## Rank computation through 997

Run `python lifted_rank.py` with python-flint, assertions enabled and a C++17 compiler. The [driver](lifted_rank.py) computes the global character coordinates and local logs as in [the earlier test](lifted.py), interleaving the three symbol families. The [integer routine](lifted_rank.cpp) takes these as native unsigned 32-bit input. It evaluates (13) with the extra valuation term and performs echelon reduction one character at a time. It checks every input equation against the solution, including unused equations. At a cup row it requires a one-dimensional nullspace as in [the cup product argument](lifted.md#tests). For regulator rows, a zero valuation column causes no loss since only positive unit pairs are requested. The restriction $p<1000$ in this implementation ensures that the unreduced additions per matrix entry are bounded by $(1+g/2)p^2<2^{32}$, and the regulator products and sums use signed 64-bit operands. Small primes through 89 are checked against the earlier scalar routines.

At deficient systems the driver uses exact row reduction with python-flint. At $m=g+1$ it first includes the symbols at 5 and 7 where available. At the nine remaining gaps it uses [the rational boundary calculation](auxiliary.py), with the following further auxiliary primes.

| $p$ | $q$ |
|---:|:---|
| 523 | 11, 13, 17, 19 |
| 547 | 11, 13, 19 |
| 571 | 11, 13 |
| 739 | 11, 17 |
| 787 | 11, 19 |
| 811 | 11, 19 |
| 859 | 13, 17 |
| 883 | 13, 17 |
| 907 | 13, 19 |

Each regulator solve must be consistent including the last column. The resulting matrix (96)–(97) is tested on the two known controls. Delete the first two columns and compute its rank over the prime field. At all 164 primes from 11 through 997, including 64 irregular primes, the rank equals $g-3$. There are **37,481 rows**, of which 81 are cup rows. The check uses 21 additional auxiliary prime calculations from the table. There were no skipped rows.

Consequently, subject to the arithmetic arguments, in the entire range $\deg D\le p-2$ the nonstandard part of the reduction is either empty or **exactly the residual line**, with all its polynomial multiplicities. Indeed [the integer lifting argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree) gives an integer multiple of that line even through degree $p-2$ since $6a<p$. Two copies cost more than $p-2$. This conclusion is stronger than the exclusion below $6d$ needed for the minimum. It does not classify points in characteristic zero or settle rank at arbitrary primes.

[Auxiliary.lean](Auxiliary.lean) checks the reduction of indices, the two wedge reductions, the degree and annulus inequalities and the integration-by-parts identity. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Auxiliary.lean` from `notes/uniform-fermat/lean`. The local analytic comparison, global arithmetic and numerical rank verification are not formalized.
