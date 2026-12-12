# A pair of binomial equations for the Fermat coefficients

**Research draft.** Each arithmetic row in [(96)–(97)](lifted.md) has a projective description by a single augmented matrix. Here we use just the initial operator and the operator at 2. The two suffice for the [finite minimum calculation](ten-thousand.md). In this application one can avoid both the general Hecke theorem and the analysis of rational symbols with singular intermediate terms. The arithmetic and analytic comparison still needs independent review.

## Normalization

Keep the notation of [the divided formula](period-regulator.md). For even $8\le n\le p-3$ put $P=p-1$, $d=n-2$, $m=P-d$, $N=P+m$, $k=\lfloor(n-4)/4\rfloor$. Write $M$ for the $2k$ by $k$ left matrix in [the two-operator calculation](cup.md#direct-computation-for-the-first-two-operators) and $b$ for its column (129). Solve
$$
                              M x=b\lambda .                                \tag{130}
$$
Extend the $k$ entries $x_i$ by $x_{d-i}=-x_i$, with a middle entry zero when applicable. The proposed row, indexed by even $2\le s<P$ and acting on $Y_{p-s}$, is
$$
 A_{m,s}=
 \begin{cases}
 \lambda B_s B_{m-s}\left(\binom ms-1\right)/(m-s), & s<m,\\
 \lambda B_m H_m, & s=m,\\
 x_{P-s},& s>m .
 \end{cases}                                                               \tag{131}
$$

* Suppose $p\nmid B_n$, and the hypotheses giving (96) hold. The actual coefficients give a solution with $\lambda=1$. If $M$ has rank $k$ this recovers them uniquely. Indeed for $s=P-i$ and $r=m+i$ the coefficient of the reversed wedge is
$$
  C_{s,r}=-4 i!(d-i)!\,A_{m,s}/(nm)
$$
by Wilson's theorem and (123). Passing to the monomial basis multiplies it by $\binom di$, giving the common factor $-4d!/(nm)$. In (124) one has $-g/(2jt)=-1/(nm)$ modulo $p$. Dividing the row-scaled right side by that same common factor gives exactly (129).
* Suppose $p\mid B_n$ and one has a nonzero scalar projection of the cup product on the long pairs. The row (97) then gives a solution with $\lambda=0$. Indeed the symbol kills the boundaries and multiplication by $K(r,s)=r!s!/m!$ in (97) converts the entries to the monomial basis up to a common nonzero scalar and reversal. When $M$ has rank $k-1$ and the augmented matrix has rank $k$, (130) forces $\lambda=0$ and determines a unique projective row. The nonvanishing input can be proved by [the simultaneous test](cup.md#a-simultaneous-order-check) together with its long-pair argument. These conditions hold at all the irregular pairs tested there. Such rows are optional for the finite calculation below.

Thus in either situation when the stated ranks hold, a single null vector of $(M,-b)$ gives the row up to scale. When these rank conditions fail one can append further operators as in (124), with their corresponding scalings.

## Only two elementary symbols

Take $2\le h\le g=P/2$. In the multiplicative group written additively use
$$
   A=D(U),\quad A'=D(-U),\quad B=D(V),\quad B'=D(-V),\quad
   C=D(UV),\quad E=D(U/V),\qquad D(u)=2-u-u^{-1}.
$$
Use $U=u^h,V=u$ for the one-variable calculation. In this notation $D(U^2)=A+A'$ and $D(V^2)=B+B'$. Write
$$
      S(A,B)=(A-B)\wedge(C+E)/2-A\wedge B .
$$
The wedges $S(A,B),S(A',B')$ are exactly the Steinberg boundaries of $D(U)/D(V)$ and $D(-U)/D(-V)$ respectively. This follows by squaring the difference, since $(D(V)-D(U))^2=D(UV)D(U/V)$, also after changing both signs.

The first operator gives $S(A,B)$. At 2 the sum (119) has the four positive terms
$$
       A\wedge(B+B')+(A+A')\wedge B+C\wedge(B+B')+(A+A')\wedge C .
$$
Replacing $U$ by $U^{-1}$ interchanges $C,E$. Average the two expressions including the subtractions $-(A+A')\wedge(B+B')-2A\wedge B$. The result is exactly
$$
                              S(A,B)+S(A',B').                              \tag{132}
$$
This averaging preserves every weighted sum since $z$ is even. At the omitted $h=\pm1$ the wedges with singular factors dropped vanish. The corresponding polynomial contributions to (124) vanish too, by alternation at equal or opposite arguments after averaging. Thus there is no need to lift either slope to a different integer.

In particular the computation uses $D_a=D(u^a)$ only with indices from $1,h,h-1,h+1,2,2h$, all prime to $p$. The first ratio and complement have limiting values $h^2,1-h^2$ at $u=1$, both units. The second ratio tends to one and its complement has a zero of order two with leading coefficient a unit, by $D(-u)=4-D(u)$. Hence the two dilogarithms on the open disk at one use respectively the analytic expansion on a nonsingular residue disk and reflection followed by the small-argument series. All nonzero factors after removing their powers of $u-1$ vary by relative amounts of absolute value less than one. This supplies the differential calculation directly, with the valuation term for the second symbol. As in [the collection of the regulator terms](period-regulator.md#collecting-the-regulator), integration constants are rational over $\mathbb Q_p$ and disappear in nonzero character.

For (125) it suffices to use the even average of the operator at 2 and take the exterior logarithmic differential of (132), zero for each Steinberg boundary. The averaging is in the arguments of the original linear substitutions, including the determinant sign on differentiation. After multiplication by $X^pY-XY^p$ one gets the divisibility of the averaged polynomial, which is enough for the even coefficients. Formula (127) now uses only unit indices. Together with the elementary expansion (129), this proves the two equations without using any auxiliary prime greater than two.

## Newton polynomials

There is a useful form with the same variable for the low and high indices. Define $D_m(X)=\binom Xm$ as a polynomial over $\mathbb F_p$. Set
$$
 V_s=\begin{cases}
 -\lambda B_s B_{m-s}/(m-s),&s<m,\\
 A_{m,s},&s>m ,
 \end{cases}\qquad
 P_q(X)=\sum_{\substack{2\le s<P\\s\ {\rm even},\ s\ne m}} q^s V_s\binom Xs
     -\tfrac{\lambda}2 q^m B_m D'_m(X).
$$
For $T,R$ even with $m<T,R<P$ and $T+R=N$, (130) is equivalent to
$$
\begin{aligned}
 P_1(T)-P_1(R)&=A_{m,T},\\
 P_2(T)-P_2(R)&=(2^m+2-2^T-2^R) A_{m,T}.                                     \tag{133}
\end{aligned}
$$
Indeed put $T=P-z,\ R=m+z$ and multiply each equation by $q^m$. The four high binomials transform by
$\binom iz=\binom{P-z}{P-i}$ modulo $p$ and the other three choices obtained by $i\mapsto d-i$, $z\mapsto d-z$. The right-side binomials satisfy $\binom{z+s}s=\binom{P-z}s$ for $s$ even. The $s=0$ difference is zero. Also
$$
 D'_m(T)=\binom Tm(H_T-H_{T-m})=\binom dz(H_z-H_{d-z})=-D'_m(R).
$$
Here $D_m(m-1-X)=D_m(X)$. Thus the harmonic correction is exactly half a difference of derivatives. The diagonal at 2 gives $2^T+2^R-2^m-2$ on the left before moving it to the right. Reversing the pair gives the other half of the equations.

## A second calculation of the two finite tests

The [replay](row_replay.py) uses [the binomial solver](cup.cpp) in `--solve` mode. It solves at full column rank and checks the returned vector against **every** input equation. It verifies both controls of (96), or of (97) when testing cup rows. For the depth test let $h$ be a missing depth and take $n=h+4,\ r=P-h,\ s=P-2$. As $B_r=0$, the shift of the regulator vanishes and the entry in [the depth table](arithmetic.txt) must be
$$
                             \frac{4x_2}{nm\,r!s!}.
$$
This recovers all 631 recorded residues, including the sign.

For the orbit calculation use all nonexceptional $n$ from 8 to the recorded last index. Obtain the columns $U$ from the same [Cauchy numerators](arithmetic.py) as before, with the signed correction at the sixth roots. This time transform each column directly to its moments by
$$
             A_j=-\frac1j\sum_{a=1}^{p-1}a^{p-j}[X^{a-1}]U(X)
                 \qquad(j=3,5,\ldots,p-2).
$$
These $A_j$ are the moments of (46), distinct from the row entries $A_{m,s}$. The formula inverts the [coefficient identity](cauchy.md#inverting-the-derivative) by power sums. With $a=\pm r^i$ for a primitive root $r$, add the two coefficients at the signs. For $p-j=2v$ use $r^{2iv}=r^{(i+v)^2}r^{-i^2}r^{-v^2}$, obtaining all the sums by one polynomial product per column. Now check (104) with the same invisible coordinates and zero moment constraints, verifying the line vector as well. All 6,448 rows needed for (104) are recovered, with the required projected ranks at all 1,225 primes. There were no skipped systems in either calculation. The prime list, unit witnesses and symmetry tests are still those of [the arithmetic calculation](arithmetic.md).

Run with assertions, python-flint and a C++17 compiler.

```sh
c++ -O3 -Wall -Wextra -std=c++17 cup.cpp -o /tmp/fermat-cup
python row_replay.py /tmp/fermat-cup newton 131
python row_replay.py /tmp/fermat-cup depths
python row_replay.py /tmp/fermat-cup orbits
```

The first command after compilation tests (133) at all uniquely recovered rows through 131. It checks 33,176 scalar identities at 776 ordinary rows and six cup rows. Nine additional ordinary systems in this broader test lack full coefficient rank with just the first two operators and are skipped here. This limitation is why the finite calculation specifies exactly which rows it uses.

[Lean](TwoOperators.lean) checks (132) in arbitrary additive groups with a biadditive alternating pairing, the duplication of $D$, the scalar normalization and the two abstract implications for (130). Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/TwoOperators.lean` from `notes/uniform-fermat/lean`. The analytic and arithmetic inputs, the polynomial coefficient computation and the finite rank checks are outside Lean.
