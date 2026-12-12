# An obstruction from the two extreme coefficients at nonsplit sixth roots

**Research draft.** Take $p\equiv5\bmod6$, $p\ge11$, $h\le(p-7)/2$. Use the [binomial moment equations](poles.md#the-five-sets-of-columns) for the $2h$ columns supported at the two sixth roots, with no cusp columns. Use $t=0,-1,1$ and [also $t=-3$](bernoulli.md). The following test suffices for full column rank. All calculations for the test are in $\mathbb F_p$.

Let $G(0)=G'(0)=0$ and $3G''=1-(G')^3$, taking coefficients only in degrees below $p$. Put
$$
 k_t(s)=1+((s+t-1)\bmod 3),\qquad
 B_t(s)=[V^{s+t+k_t(s)}]G(V)^{k_t(s)} .
$$
For every $4\le s<h$ check
$$
                    (B_{-3}(s),B_{-1}(s))\ne(0,0).                           \tag{70}
$$
This holds at all **886 primes** in the indicated residue class between 11 and 15,000. Hence, subject to the earlier arithmetic arguments, at the **regular** primes in this range a rational effective divisor of degree below $p-5$ specializing entirely to the sixth-root pair is supported on the pair in characteristic zero. Indeed the two cluster sizes agree by Frobenius, and the [first nonzero digit](README.md#at-a-sixth-root-point) would contradict the rank conclusion. At 11 the original pole count already suffices. The rank test concerns the indicated columns. It does not permit extra cusp columns.

## Changing the parameter

Take a root $w$ of $w^2-w+1=0$, put $w'=1-w=w^p$, $\delta=w-w'$ and use $Z=(u-w')/(u-w)$. This identifies the projective line over $\mathbb F_p$ with the $(p+1)$st roots of unity. Indeed $Z^p=1/Z$ and the map is injective. The excluded parameters $0,1,\infty$ correspond precisely to the cube roots of unity.

For $x$ near $w$ introduce formal coordinates
$$
 V=w'\log(x/w)+w\log((1-x)/w'),\qquad
 G=w\log(x/w)+w'\log((1-x)/w').
$$
The first has nonzero derivative. The derivative of the second with respect to the first is $z=(x-w)/(x-w')$. Differentiation gives $3z'=1-z^3$ since $(x-w')^3-(x-w)^3=-3\delta x(1-x)$. Thus $G$ is the series in (70), starting at $V^2/6$ with all degrees congruent to two modulo three. It is the same at the opposite center.

Write $B_e(x;u)$ for the binomial sums in (23), distinct from the test coefficients in (70). Modulo positive powers of $x-w$ of degree at least $p$, replace $x^p$ by $w'$. We have
$$
 B_0(x;u)=\frac{Z-1}{1-ZG'(V)},\qquad
 \frac{x(1-x)}{u-x}\frac d{dx}
                  =\frac{1-Z}{1-ZG'(V)}\frac d{dV}.
$$
Use the inverse of $V-ZG(V)$, whose derivative in the new variable is $1/(1-ZG'(V))$. Lagrange inversion and the recurrence give
$$
 B_e(w;u)=(Z-1)(1-Z)^e \Phi_e(Z),\quad
 \Phi_e(Z)=\sum_{k=0}^e\frac{(e+k)!}{k!}
                 [V^{e+k}]G(V)^k\,Z^k.                                      \tag{71}
$$
In fact the $e$th derivative of the inverse derivative at zero is $e![V^e](1-ZG(V)/V)^{-e-1}$. We need $e\le h$, hence $2e<p$. In particular $\Phi_0=1$ and for $e>0$ only $1\le k\le e$ with $e-k$ divisible by three occur. The leading coefficient at $k=e$ is $(2e)!/(6^e e!)\ne0$.

Divide the row of index $t$ by $(Z-1)(1-Z)^t$. By (24) and $u-w'=\delta Z/(Z-1)$, the two columns at order $s$ become, after absorbing nonzero constants independent of $t$,
$$
              Z^s\Phi_{s+t}(Z),\qquad
              (-1)^{1+t}Z^{-1-t-s}\Phi_{s+t}(1/Z).                           \tag{72}
$$
We use this when $s+t\ge0$. For $s+t=-1$ the column vanishes. We postpone $t=-3$ until the remaining lower indices have gone.

## Removing the excluded parameters

Suppose a linear combination with coefficients $a_s,b_s$ on the respective sides vanishes at every allowed parameter in all four rows. Read exponents modulo $p+1$ with representatives $0,\ldots,p$. For each row the resulting polynomial is divisible by
$$
                    \frac{Z^{p+1}-1}{Z^3-1}.
$$
Since the quotient after this division has degree at most two, the coefficients are periodic with period three throughout this list. For each reflected column the smallest exponent is $p-2s-2t$, at least seven for the rows used here. The change $Z\mapsto1/Z$ and multiplication by the common factor in (72) interchange the sides, so the following argument works at both ends.

In the row $t=-1$ the list of possible indices on the first side at powers zero through five is
$$
                   \varnothing,\ \{1\},\ \varnothing,\ \{2\},\
                   \varnothing,\ \{3\}.
$$
All three listed coefficients are nonzero multiples of their column coefficients by (71). Periodicity kills $a_1,a_2,a_3$, and likewise $b_1,b_2,b_3$. In the row $t=0$ power zero gives $a_0$ and power three has no possible entry, so $a_0=b_0=0$. We can now use all four rows in (72) with $s\ge4$. Their first three coefficients are zero, so each coefficient at every power must vanish.


## The two edges

Separate the first-side indices by their residue modulo three. The powers of a column $s$ are congruent to $2s+t$ modulo three. Thus only reflected indices $i\equiv 2s-2\bmod3$ can interact with this block, independently of $t$, since their powers are congruent to $p-2i-2t$.

If any first-side coefficient in this block survives, there is a reflected one as well. Otherwise the largest first-side index would give the unique highest power by (71). The same holds after interchanging the sides. Write $s$ for the **least** surviving first-side index in the block and $S$ for the **greatest** reflected index in the matching block. In each row the first possible exponent on the first side is $s+k_t(s)$. No larger index in the block can contribute there since it is at least $s+3$ and its constant term in $\Phi$ is zero. The coefficient at this power is a unit times $a_s B_t(s)$. On the reflected side the first exponent is exactly $p-2S-2t$, with a nonzero coefficient.

In particular at $t=1$ we must have
$$
                         s+k_1(s)+2\le p-2S .
$$
For $t=-3,-1$ we always have $k_t(s)+2t<k_1(s)+2$ since $1\le k_t(s)\le3$. Thus the first possible exponent at each of those rows is strictly smaller than the first reflected exponent. Both $B_{-3}(s)$ and $B_{-1}(s)$ must vanish, proving the criterion.

## Checks

Run `python obstruction.py` with python-flint and assertions enabled. The [program](obstruction.py) first checks (71) against the original binomial sums for all parameters at nine primes from 11 to 113. For the larger search it computes $z$ by Newton iteration on $\int_0^z dt/(1-t^3)=V/3$, integrates once more and checks the differential equation. Among 3,110,514 indices there are 417 zeros of the first coefficient and none simultaneous with a zero of the second. It checks the algebra also at irregular exponents, without drawing the arithmetic conclusion there.

[Obstruction.lean](Obstruction.lean) checks the cubic identity, the base simplification, exponent bounds, block matching and the implication of the last inequality for both offsets. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Obstruction.lean` from `notes/uniform-fermat/lean`. The series calculation and the nonvanishing test remain outside Lean. Neither (70) for unbounded $p$ nor the mixed cusp case is proved here.
