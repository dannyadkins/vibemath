# Comparing both ends after clearing the cusp poles

**Computer-assisted research draft.** Let $p\ge11$ be a regular prime congruent to $5$ modulo $6$. Suppose a rational effective divisor of degree below $p-5$ has only the five standard reductions. Write $A\ge B\ge C$ for its cusp counts and $h_0$ for its count at each of the two sixth roots. The counts at this pair agree by Frobenius. Put
$$
       M=\sum_{a\in\{A,B,C\}}\max(1,a-2)
$$
with repeats included. The divisor is supported on the five standard points in characteristic zero if **either** of the following holds.
$$
                   h_0\le18,\qquad M+4h_0\le p+15 .                         \tag{75}
$$
Thus the second bound allows unbounded sixth-root multiplicity. We use the [first nonzero digit argument](README.md#at-a-sixth-root-point), [binomial rows](poles.md) and [fourth equation](bernoulli.md). The arithmetic arguments need independent review.

## The quotient

Use the parameter $Z=(u-w')/(u-w)$ and the two sixth-root columns in [equation (72)](obstruction.md#changing-the-parameter). Work with the row $t=-3$ divided by $(Z-1)(1-Z)^t$. Write $h$ for one plus the largest index with a nonzero sixth-root coefficient in the triangular basis of (72), or zero if none. The two sides have the same $h$ since conjugation exchanges the columns up to units. We have $A+B+C+2h\le p-6$.

If $h\le9$, the [previous pole argument](bernoulli.md#more-nonsplit-clusters) applies with this effective length. Indeed it only needs upper bounds on the occurring indices. At $h=0$ the same argument uses just the cusp columns. Otherwise put $d=h-4\ge6$, $L=2d+3$. The row sum $F$ has extreme Laurent powers $2-L$ at zero and $L$ at infinity. In fact the columns for $s\ge3$ are
$$
                 Z^s\Phi_{s-3}(Z),\qquad Z^{2-s}\Phi_{s-3}(1/Z)
$$
up to units. Their end coefficients are nonzero by (71). The column at $s=2$ vanishes and those at $s=0,1$ are polynomials of degree at most two, since the original polynomials in $u$ of degree at most two acquire the factor $(Z-1)^2$.

At the three cusp parameters $\xi^3=1$, put $b_\xi=\max(1,a_\xi-2)$ where $a_\xi$ is that cusp count. By [the cusp formula](mixed.md#the-normalized-cusp-columns) with $t=-3$, the pole order is bounded by $b_\xi-1$. A cusp term is regular at zero with growth at infinity of degree at most two. If corrections are possible, put the largest cusp first as in [the pole calculation](poles.md#the-five-sets-of-columns). A correction at index $a$ introduces a power $j$ of $(1-u)/u$, with $a+j\le a_\xi$. This preserves all three bounds. The possible pole of that ratio at $u=0$ is at this first cusp.

Set $D(Z)=\prod_{\xi^3=1}(1-Z/\xi)^{b_\xi}$. Then
$$
                 Z^{L-2}D(Z)F(Z)=(1-Z^{p+1})Q(Z),\qquad
                 q=\deg Q=M+4d+3-p.                                         \tag{76}
$$
Indeed the left side is a polynomial of degree $M+2L-2$ with nonzero constant term. It vanishes at the allowed arguments by the fourth equation and at the three omitted ones by the spare factor in $D$. Thus $Q(0)\ne0$ and $q\ge0$.

Read (76) at zero and in the reversed polynomial at infinity. Write $Q^*=Z^q Q(1/Z)$, $D^*=\prod(1-\xi Z)^{b_\xi}$. Both
$$
        Q/D,\qquad Q^*/D^*                                                    \tag{77}
$$
belong modulo $Z^{2d}$ to the span of the same $d$ columns
$$
 E_j(Z)=Z^{2j}\frac{Z^e\Phi_e(1/Z)}{[Z^e]\Phi_e(Z)},
 \qquad e=d-j,\quad 0\le j<d .                                              \tag{78}
$$
For example at zero the cusp and low-order terms begin at degree at least $L-2=2d+1$ after shifting. The reflected column at $s=h-1-j$ gives (78), and $s=3$ begins at degree $2d$. The factor $1-Z^{p+1}$ has no effect. The other end is identical up to a constant multiplier.

Each $E_j$ starts with $Z^{2j}$ and the next offsets are divisible by three. Write $R_{e,i}$ for the coefficient at offset $3i$ and $R_e=R_{e,1}$. By (71),
$$
 R_{e,i}=6^{3i}\frac{(e)_{\underline{3i}}}{(2e)_{\underline{3i}}}
 [V^{3i}](6G(V)/V^2)^{e-3i},
 \qquad R_e=-\frac{(e-2)(e-3)}{5(2e-1)} .
$$
Here the falling factorial formula is used only for $3i\le 2e-1$, with the coefficient zero when $3i>e$. For $f$ either series (77) normalized to constant term one, the first five odd positions give
$$
 \begin{aligned}
 f_1&=0,\quad f_3=R_d,\quad f_5=f_2 R_{d-1},\quad f_7=f_4 R_{d-2},\\
 f_9&=R_{d,3}+(f_6-R_{d,2})R_{d-3}.                                         \tag{79}
 \end{aligned}
$$
In particular $\Delta=R_{d-1}-R_d\ne0$, since $2(d-3)(d+1)\ne0$ and $2d<p$.

## Arbitrary cluster size when the quotient has degree at most two

Let $\sigma=\sum b_\xi/\xi,\ \tau=\sum b_\xi\xi$. Put $P_i=M,\sigma,\tau$ for $i\equiv0,1,2\bmod3$ respectively. Then $[Z^i]\log(1/D)=P_i/i$ through the required precision. At infinity swap $\sigma,\tau$. Rotating $Z$ by any cube root preserves (78) as a space. Always reduce $M$ modulo $p$ using $M\equiv q-4d-3$.

For $q=0$, (79) at the two ends gives $\sigma=\tau=0$. In this case
$$
               f=(1-Z^3)^{-m},\qquad m=-(4d+3)/3                              \tag{80}
$$
through the precision in use.

For $q=1$, the equations $f_1=0$ give $Q/Q(0)=1-\sigma Z$ and $\sigma\tau=1$. Comparing the two cubic coefficients gives $\sigma^3=\tau^3=\pm1$. After a rotation $\sigma=\tau=\pm1$. With $+1$ we again have (80). With $-1$ we get $f_2=-1$ and $[Z^5]\log f=0$, contradicting $f_5-f_2 f_3=\Delta f_2$.

For $q=2$, write $Q/Q(0)=1-sZ+tZ^2$ with $t\ne0$. By $f_1=0$, $\sigma=s$ and $\tau=s/t$. Comparing $f_3$ at both ends gives
$$
                        (t^3-1)(s^3-3st)=0 .
$$
If $s=0$ then $f_2=t$ and $[Z^5]\log f=0$, again impossible. Suppose $s^2=3t$ with $s\ne0$. Set $x=s^3,y=(s/t)^3$, so $xy=27$. Then $f_2=(9-x)/(6s)$ and $[Z^5]\log f=(27+x^2)/(45s)$. This follows by using the power sum $s^5-5s^3t+5st^2$ of the two reciprocal roots. Hence
$$
            15\Delta(9-x)=2(27+x^2),\qquad
            15\Delta(9-y)=2(27+y^2).
$$
Cross multiplication and $xy=27$ give $18(x-y)(x+y)=0$. If $x+y=0$ subtract the two equations and use $\Delta\ne0$. Thus $x=y$ and $t^3=1$ in every surviving case.

Rotate to $t=1$. Then $\sigma=\tau=s$. For $s=2$ or $-1$, $1-sZ+Z^2$ has reciprocal roots among the cube roots, and its power sums are $2,s,s$ according to the residue modulo three. We get (80) once more. This leaves two polynomial tests.

* In (80) compare $f_3,f_9$ in (79), using $f_{3i}=m(m+1)\cdots(m+i-1)/i!$. The resultant in $d$ after clearing the variable denominators has numerator
$$
            2^{42}\cdot13\cdot17\cdot37^2\cdot113\cdot149\cdot239
                    \cdot677\cdot2671\cdot10994041 .
$$
Here $p\ge29$ since $h\ge10$ and $p\equiv5\bmod6$. At $113,149,239,677$, the only possible remaining primes, the equation pair has no common solution in $6\le d\le(p-4)/4$. The upper bound follows from $M\ge3$ and $q\le2$.
* In the remaining quadratic case take the four differences in (79) at indices $3,5,7,9$, clearing the variable denominators and dividing the equations at $5,7$ by $(s-2)(s+1)$. Eliminate $s$ by taking the resultant of the first with each of the others. Take the numerator polynomials in $d$ and then the resultants of the first of these with each of the last two. Their gcd is
$$
                       2^{273}3^{24}5^{47}13^2\cdot23\cdot37^{15} .
$$
No possible $p$ divides this.

The [computation](edges.py) uses rational polynomial arithmetic. The denominator factors of the variable ratios divide the falling factorial denominators before cancellation, up to constants supported at small primes. The constants in the series through the ninth offset and the normalizations in `ratio` only involve primes at most eleven. The resultant tests are necessary even at losses of degree modulo $p$, by the Sylvester determinant. This excludes $q\le2$ independently of the size of $d$, proving the second case of (75).

## Larger quotient degrees for clusters through size eighteen

For the remaining part of (75), take $p\ge71$ since the smaller primes are covered by the [finite calculations](../README.md). Now $6\le d\le14$. For $q\ge2$, $M=p+q-4d-3>3$ so at least one cusp count exceeds three. The degree budget gives
$$
          q\le2d-8-\min(A,3)-\min(B,3)-\min(C,3)\le2d-11 .
$$
If $q>2d-17$, at least one $b_\xi=1$. Rotate to make $b_1=1$ so $\sigma+\tau=3-M$. If $q>2d-14$, at least two $b_\xi=1$. In that case rotate to place the largest count at $1$, giving $\sigma=\tau=M-3$.

For the resulting 72 pairs $6\le d\le14,\ 2\le q\le2d-11$, the following integer operations certify that the two span conditions force $Q(0)=0$. Including $q=2$ gives some overlap with the previous test.

1. Keep $\sigma,\tau$ as two independent variables when $q\le2d-17$, put $\sigma,\tau=(3-M)/2\pm x$ in the intermediate range and substitute their common value in the last range. Expand $1/D=\sum c_k Z^k$ by $k c_k=\sum_{i=1}^k P_i c_{k-i}$ with $c_0=1$. Multiply by the unknown $Q$. At the other end exchange $\sigma,\tau$ and reverse the coefficient list of $Q$.
2. Subtract multiples of (78) at each even position to clear that position. Take the odd positions as equations in $Q_0,\ldots,Q_q$ and clear denominators. The only inversions in this step and the series expansions are of units since $2d+2<p$.
3. Multiply by monomials in the remaining variables up to a degree limit, increasing the limit when needed. With two variables keep just the equations of weight zero modulo three, giving weights $1,-1,k$ to $\sigma,\tau,Q_k$ respectively. Dropping equations only weakens the test. Treat every distinct monomial times $Q_k$ as a separate column.
4. Find integer combinations of rows giving $n Q_0=0$ with the gcd of the resulting $n$ supported at primes at most 53. For this, a modular pivot search chooses square subsystems. Solve over the rationals and clear denominators. Each combination is **verified over the integers on every column** before its multiplier is used, independently of the pivot search. Thus $Q(0)=0$, contradicting (76).

Run `python edges.py` with python-flint and assertions enabled. [Edges.lean](Edges.lean) checks the degree budget, the restrictions on the cusp counts, the precision bound and algebraic steps in the quadratic case. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Edges.lean` from `notes/uniform-fermat/lean`. The rational functions, resultants and row combinations have not been formalized. Neither the unrestricted span obstruction nor the full minimum follows here.
