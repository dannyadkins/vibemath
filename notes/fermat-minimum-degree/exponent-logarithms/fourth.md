# A fourth linear condition from the standard pair

The [three leading coordinates](README.md) suffice in many cases. The following strengthening of that argument works at regular primes. For example it gives the [permutation test](permutation-descent.md) at 71 and 107. The argument is a proof draft.

Use $P=p-1,\ g=P/2$ and the notation of the first test. Retain a wild factor $H_r:v^p=t(1-t)^r$. Write $D_k(z)$ for the coordinates of the vector $z$ in the basis $(C_i i^k)_{i\in I_r}$, $-1\le k\le g-2$. Let $G$ be the image of the standard conjugate sixth-root pair less twice the point over infinity. We will compute
$$
 a=D_2(\log G\bmod p),\qquad b=D_3(\log G\bmod p)
$$
up to a common nonzero factor. If $a\ne0$, an additional constraint on the digit $z=p^{-n}\log E\bmod p$ of a rational class as in (1) is
$$
 aD_3(z)-bD_2(z)=0. \tag{5}
$$

Indeed $B_3$ has exact depth three. The local construction applies with $l=g-3\ge2$. Evaluation of $1-t$ gives a nonzero digit at filtration $P-3$, of character $\chi^{-3}$ distinct from that of the torsion line. The same argument as for $B_1$ proves exactness. On the other hand a nonzero rational logarithm cannot have depth congruent to three modulo $P$, because the global first descent has only even characters.

For any integer $u$ with $ua\equiv D_2(z)$, replace $E$ by $E-p^n uG$. Its first three coordinates vanish by (1), and its fourth by the choice of $u$. Since each of the first four coefficients in the integral logarithm basis is now divisible by $p$, a nonzero coordinate at $k=3$ would force depth exactly $nP+3$. This proves (5). To apply (1) to the integral logarithm of $G$ itself use $pG$ and $n=1$. This deduction does not require $G$ to generate the rational points.

## An analytic disk through the three cusps

Use a new variable $X$ and set
$$
 s=\frac{X-1}{(r+1)X},\qquad v=s(1-s)^r,\qquad
 t=s^p(1+pW)^{-r},\qquad 1-t=(1-s)^p(1+pW).
$$
The equation for $W$ is
$$
 \frac{X^p}{p}\left[s^p(1+pW)^{-r}+(1-s)^p(1+pW)-1\right]=0 .
$$
All coefficients are integral polynomials in $X$ of degree at most $p$. The constant in $W$ is integral by the binomial theorem. Modulo $p$ its linear coefficient is $X^p(1-(1+r)s)^p=1$, and the coefficient at $W^j$ is divisible by $p^{j-1}$ for $j\ge2$. Thus there is a unique integral restricted-series solution on the closed unit disk. More precisely one can take
$$
 W=\sum_{n\ge0}p^n W_n(X),\qquad\deg W_n\le(2n+1)p
$$
with integral polynomials. Solve one digit at a time after isolating $W$ with coefficient one. The remaining linear term costs a factor $p$. In degree $j\ge2$ of $W$, contributing to digit $n$ uses indices of sum at most $n-j+1$. The degree is at most $p+[2(n-j+1)+j]p\le(2n+1)p$. Carries from lower digits preserve the bound. Thus the solution converges on an open disk strictly larger than the unit disk, with $|pW|<1$ there after shrinking.

This gives an analytic map into the smooth projective curve. At $X=0$ the poles of $t,v$ have orders $p,r+1$. At $s=1$ the zeros of $1-t,v$ have orders $p,r$, and at $s=0$ the zeros of $t,v$ have orders $p,1$. For instance at infinity one can use a monomial in $t,v$ of order one as a local parameter, since the orders are coprime. Its pullback is $X$ times a unit. The same argument works at the two finite branches. Away from those three points the affine equations already define a map to the smooth locus.

At $s=0,1$ and at either root of $s^2-s+1=0$ one has $W=0$ by substitution and uniqueness. The corresponding $X$ are integral. For the latter assertion the only issue is reduction to $t_*=1/(1+r)$. The polynomial $(s^p+(1-s)^p-1)/p$ vanishes at each sixth root. Its value at $t_*$ modulo $p$ is $q_p(t_*(1-t_*)^r)/(1+r)$, with $q_p(u)=(u^{p-1}-1)/p$, nonzero by wildness. Thus the points for the two sixth roots really are the two in $G$.

## Integrating modulo the exponent

Lift $C_i=t_*^i(1-t_*)^{b_i}$ in $\mathbb Z_p^\times$. Substituting into the differential gives
$$
 \frac{\eta_i}{C_i}
 =\frac{1+r}{r}\,
 \underbrace{(X-1)^{i-1}(X+1/r)^{b_i-1}X^{p-i-b_i-1}}_{H_i(X)}
 \ \frac{(1+pW)^{-h_i}}{X^p(1-(r+1)t)}\,dX.
$$
The last fraction reduces to one. Its digit of order $n$ has degree at most $2np$. Indeed for powers of $pW$ of positive exponent $j$ the bound is $(2n-j)p$. In the denominator the extra polynomial factor $X^p s^p$ costs at most $p$. The constant digit of the denominator is one since $1-(1+r)s=X^{-1}$. Products and inversion at constant digit one preserve the claimed bound.

The abelian integral based at $X=0$ can be computed on this disk as in the [local construction](README.md#local-classes-with-prescribed-leading-logarithms). Since $H_i$ has degree $p-3$, the primitive of digit $n$ has indices at most $(2n+1)p-2$. For $n\ge2$ these are less than $p^n$ and the integrated terms vanish modulo $p$. The losses are at most logarithmic in $n$, so the integrated series converges. Digit one can contribute only in degrees $p,2p$. Removing the common scalar $(1+r)/r$, the integral is therefore integral and reduces to
$$
 R_i(X)+A_i X^p+B_i X^{2p},\qquad R_i(X)=\int_0^X H_i(z)\,dz\bmod p .
$$
The cusps at $X=1,-1/r$ differ from the one at $0$ by $p$-torsion, by the divisors of $t,1-t$. Thus the integral vanishes at those two arguments. The trace over the sixth-root pair takes the same values on $X^p,X^{2p}$ as on $X,X^2$. It suffices to subtract from $R_i$ its quadratic interpolation at $0,1,-1/r$ and sum at the two sixth-root arguments.

Those arguments have sum $(1-r)/(1+r+r^2)$ and product $1/(1+r+r^2)$. [The calculation](fourth.py) uses the resulting power-sum recurrence. In detail let $S_m$ be their sum of $m$th powers and $u=-1/r$. Choose $w_1,w_2$ with $w_1+u^m w_2=S_m$ for $m=1,2$. Weight the coefficient of $X^{m-1}$ in $H_i$ by $(S_m-w_1-u^m w_2)/m$. Applying the inverse Vandermonde matrix to these sums now gives the required coordinates up to the common factor. If $a=0$ the program inserts a zero row and uses only the original three equations.

## Finite tests

At 71 and 107 the extra condition is used on 66 and 102 factors respectively. The [permutation program](permutations.py) applies the same four rows to the cusp, sixth-root, nonstandard and correction columns. It verifies all 79 and 47 positive multiplicity patterns respectively. At 61 all 232 patterns already pass using three rows. In all three cases the [standard-disk program](certificate.py) uses three rows throughout. These checks suffice for permutation invariance. At 107 the [weighted congruence](residue-test.md) also excludes invariant divisors with nonstandard support. At 61 the [degree-eight search](sixty-one.md) complements the congruence.
