# A single sequence of integer matrices for the nonsplit disks

**Computer-assisted research draft.** Let $p\ge11$ be a prime congruent to five modulo six. For an effective divisor of degree at most $p-6$ specializing only to the five standard points, write $A\ge B\ge C$ for the cusp counts and $h$ for the common count at each sixth root. Assume the [three logarithm equations](poles.md#the-five-sets-of-columns) at all arguments, available in particular in the proof draft for regular primes. Put
$$
                                  L=\max(B,2h).
$$
We give two explicit **integer** matrices depending only on $L$. If both have full column rank modulo $p$, the divisor is supported on the centers already in characteristic zero. The integer rank certificates below give this conclusion for $L\le170$, with **no upper limit on $p$ or $A$**. The calculations and geometric argument require independent review.

Unlike the [nested computation](nested.md), these matrices require neither $g=(p-1)/2$ nor the value of $p$ for their construction. To cover all nonsplit standard configurations by this test it suffices that for every $L$ the two determinantal divisors of maximal order have no prime factor $p>L+6$ congruent to five modulo six. That assertion is open.

## The matrices

Use one matrix for each parity $\epsilon=0,1$. Rows are indexed in order by
$$
                 0\le i\le L+3,\quad i\equiv\epsilon\bmod 2,\quad
                 t=-1,0,1.
$$
Include columns $X_a$ for $1\le a\le L$ and $Y_s$ for $0\le s<\lfloor L/2\rfloor$. In order of increasing $a$, append $X_a$ followed, at even $a$, by $Y_{a/2-1}$.

For the first group take
$$
 X_a(i,t)= a^{t+1}[z^{a+t-1}](1-z)(2z-1)^i
                                   \prod_{j=0}^{a-1}(a-jz).                   \tag{106}
$$
A coefficient of negative index is zero.

For the second group put $b(z)=1+3z+3z^2$. Begin with $D_{0,0}(y)=1$ and put $D_{e,k}=0$ outside $0\le k\le e$. Define
$$
 D_{e+1,k}=b(y)\big(D'_{e,k}+(e+k)D_{e,k-1}\big),\qquad
 T_e(z)=\sum_{k=0}^e D_{e,k}(0) z^{e-k}.
$$
For $e=s+t\ge0$ take
$$
 Y_s(i,t)=(-3)^{\lfloor i/2\rfloor}(-1)^e\,3^{s+1-e}
       [z^{2e}]\, b(z)(1+z)^s(1+2z)^i T_e(z).                                \tag{107}
$$
At $s=0,t=-1$ put the entry equal to zero.

## Replacing the finite sum by residues

Arrange the cusp of size $A$ at the parameter infinity in (22). Since $A+B+C+2h\le p-6$,
$$
                         A+L+6\le p,\quad L+6<p .
$$
For the strict inequality, if $A=0$ use that $2h$ is even and $p$ odd. Test each of the three rows by multiplication by
$$
                          P_i(u)=u(1-u)(2u-1)^i
$$
followed by summation over $u\in\mathbb F_p\setminus\{0,1\}$. The entire term at infinity, including corrections, disappears. Indeed it is polynomial of degree at most $A-1$ when present, by the cusp formula and the [correction bound](nested.md#coefficient-equations). After multiplication the degree is at most $p-2$, and the polynomial vanishes at $0,1$.

For a column $f(u)$ at any other center apply the residue theorem on the projective line to $P_i(u) f(u)\,du/(u^p-u)$. The growth numerator at infinity is at most $u^{p-2}$ by (22)–(24), so there is no residue there. Each allowed parameter has residue $-P_i(u)f(u)$. At a potential pole $\alpha$ of a column replace $u^p-u$ by $\alpha^p-u$ for computing the residue. In fact at $0,1$ the difference of the reciprocals has order at least $p-2$, while $P_i f$ has pole order at most $L$. At the two sixth roots the difference has order at least $p$, and the pole order is at most $2h+1$. The cusp terms at the opposite finite cusp and all the sixth-root columns at the finite cusps contribute zero because of $P_i$.

At $u=0$ the replacement is $-u$. The residue from the first column of (22) is exactly $-X_a(i,t)/(a!a)$. By reflection $u\mapsto1-u$, the column at $1$ gives this same residue times $(-1)^{1-a+i}$. Thus for each fixed parity there is just one unknown per order, and taking both parities separates the two centers.

## The sixth-root residue

Put $w^2-w+1=0$, $w'=1-w=w^p$, $\delta=w-w'$. For $e=s+t\ge0$ the residue at $u=w$ for (24) is
$$
 -\operatorname{Res}_{u=w} P_i(u)(u-w')^s
      \left.\left(\frac{x(1-x)}{u-x}\partial_x\right)^e
          \frac{1}{u-x}\right|_{x=w}du .                                      \tag{108}
$$
Indeed in (23) the factor $u-x^p$ is constant for the derivatives. It cancels the denominator $w'-u$ with a minus sign. The additional $-1$ in $B_0$ gives no residue, and $B_{-1}(w;u)=0$ handles the negative index.

Set $u=w+\delta z$, $x=w+\delta y$. Then $\delta^2=-3$, $u(1-u)=b(z)$ and the operator becomes $-b(y)\partial_y/(3(z-y))$. After $e$ applications of $b(y)\partial_y/(z-y)$ to $1/(z-y)$ one obtains
$$
                   \sum_{k=0}^e D_{e,k}(y)(z-y)^{-1-e-k}
$$
by direct differentiation. At $y=0$ this equals $z^{-1-2e}T_e(z)$. In (108) the $\delta$ in $du$ cancels the one in the original denominator. The remaining factors give the exact residue
$$
                    -\frac{\delta^{s+\epsilon}}{3^{s+1}}Y_s(i,t).
$$
Here it is essential to retain the row-dependent factor $(-3)^{\lfloor i/2\rfloor}$ in (107). It cannot be discarded in a system also containing the cusp columns. Reflection gives the other column times the sign $(-1)^{s+i}$ relative to this one, since $B_e(1-w;1-u)=B_e(w;u)$ by (23).

Consequently full column rank for both parities kills every coefficient outside infinity. Finish with $t=0$ and the [leading pole at the largest cusp](nested.md#eliminating-a-large-cusp). The first nonzero digit is impossible, so the divisor is supported on the centers. For $L=0$ the same last argument works directly.

## Exact rank certificates for all primes at a fixed size

Let $n_L=L+\lfloor L/2\rfloor$. Each parity has at least $n_L+5$ rows. Form an integer square matrix by taking for row $j$ a combination of rows $j,\ldots,j+5$ of the rectangular matrix, using fixed integer coefficients. Order the columns as above. A single computation at the largest size supplies determinants at **every** smaller size, since the first $n_L$ columns involve just the variables at size $L$, and the first $n_L$ combinations use only allowed rows there.

The [driver](residual.py) transposes this square matrix. For each parity and each $L$, take the gcd of the resulting leading determinants of order $n_L$ from several choices of the combinations. Remove every prime factor of $(L+6)!$ by repeated gcds. If the result is one, every prime $p>L+6$ has some square combination of full rank. No randomness assumption is involved. The pseudorandom coefficients merely select the combinations whose determinants are calculated exactly.

The [integer computation](residual.cpp) uses distinct primes $2^{27}<q<2^{28}$ checked by trial division. It performs elimination without interchanges, skipping a prime if a pivot fails. At a successful prime the product of the first $j$ pivots is the desired determinant of order $j$ modulo $q$. The delayed reductions are safe since there are at most 255 rows and each step adds less than $2^{56}$ to a reduced initial entry. The script reconstructs each signed determinant by the Chinese remainder theorem. If the first $j$ row sums of absolute values have bit lengths $b_i$, the absolute determinant is below $2^{\sum b_i}$ by expansion. Reconstruction stops once the modulus exceeds twice that bound. The leading determinants of orders $1,3,11,24$ when present are also computed directly with FLINT and compared.

Use python-flint, a C++17 compiler, GMP including the C++ interface, and assertions enabled. The comparison reconstructs 41,976 entries by the direct binomial sums at the eight primes $11,17,23,29,41,47,53,59$ with $L=p-7$.

```sh
c++ -O3 -std=c++17 residual.cpp -lgmpxx -lgmp -o /tmp/fermat-residual
python residual.py compare
python residual.py /tmp/fermat-residual 170
```

At size 170, the even row group uses seeds $0,1,2$ and the odd group uses $0,1$. After combination and removal of the small factors the gcd is one for both parities at every size from 1 to 170. The final determinants have bit lengths 154,020, 153,994, 153,994 and 154,267, 154,241 respectively.

[Residual.lean](Residual.lean) checks the degree and size budgets, the row count, the local coordinate identities, the parity implication and uniqueness of reconstruction from the size bound. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Residual.lean` from `notes/uniform-fermat/lean`. The residue calculation, the numerical matrix construction and the determinants remain outside Lean.
