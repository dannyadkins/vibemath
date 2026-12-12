# Eliminating the cusp columns before the sixth-root test

**Computer-assisted research draft.** Let $p\equiv5\bmod6$, $p\ge11$, and let the cusp column counts be $A\ge B\ge C\ge0$. Put $m=A+B$. Use $h$ columns at each sixth root, with
$$
                       A+B+C+2h\le p-6.
$$
Take the [three binomial moment rows](poles.md#the-five-sets-of-columns) at every parameter. Suppose $h\ge10$, $1\le m\le46$ and use the ordinary cusp columns, without corrections. Then in a vector killed by these rows all **cusp coefficients** vanish. This test is uniform in $p$ and $h$ in that range. It uses an integer row reduction in sizes depending only on $m$.

Consequently at regular primes $p\equiv5\bmod6$ with $11\le p\le15000$, the [standard disk exclusion](poles.md) extends to the case $A+B\le46$, where $A,B$ are the two largest cusp cluster sizes. This uses the [extreme-coefficient check](obstruction.md) on the remaining two groups of columns. The earlier arithmetic arguments need independent review. For $h\le9$ use [the previous result](bernoulli.md#more-nonsplit-clusters), and for $m=0$ use the extreme-coefficient test directly. Corrections require $A>(p-1)/2$ by [equation (3)](README.md#at-a-cusp), possible here only for $p<93$. Those exponents are already covered by the earlier finite results. Otherwise, at the first nonzero logarithm level, there are no corrections. The cusp coefficients are zero by this calculation, and all the other coefficients are zero by (70), contradicting the Newton identities. The argument requires a divisor supported in the five disks in reduction.

## The normalized cusp columns

Use $Z=(u-w')/(u-w)$ as in [equation (72)](obstruction.md#changing-the-parameter), with $\delta=w-w'$. Let $\xi$ denote the image of the corresponding cusp parameter. For $u=0,1,\infty$ these are $-w,-w',1$ respectively. Write $T=Z/\xi$ and
$$
                   v(T)=\frac{w-w'T}{1-T}
                        =\frac12+\frac{\delta(1+T)}{2(1-T)} .
$$
After dividing by $(Z-1)(1-Z)^t$ as in (72), the three cusp columns of index $a$ have the common form
$$
         C_{\xi,a,t}(Z)=\xi^{1+t}\frac{(-a)^t}{(1-T)^{1+t}}
                                             \binom{a v(T)-1}{a-1}.          \tag{73}
$$
For $u=0$ as pole, use $1/u=v(T)$ and $\binom{a/u}a=u^{-1}\binom{a/u-1}{a-1}$. For $u=1$ as pole use $1/(1-u)=1-v(T)$ and reverse the factors in the binomial, cancelling the sign in (22). At infinity use $1-u=v(Z)$. These calculations use the ordering of the three cusps in (22), independently of the ordering by size.

For $t=-1,0,1$ the only possible pole of (73) is at $\xi$, of order at most $a+t$, and the function is bounded at infinity. Up to a nonzero column scalar independent of $t,\xi$ the expression is
$$
       \xi^{1+t}(-a)^t\, P_a(T)/(1-T)^{a+t},
$$
where
$$
 P_a(T)=(1+T)^{\mathbf1_{2\mid a}}
    \prod_{1\le i<a/2}\big(-3a^2(1+T)^2-(a-2i)^2(1-T)^2\big).
$$
Indeed pair the factors at $i$ and $a-i$ and use $\delta^2=-3$. This introduces only powers of two, $\delta$, $a$ and factorials up to $a-1$ in the discarded scalar.

## Removing the poles at the excluded arguments

Let $F_t(Z)$ be the linear combination of the first and reflected sixth-root columns of (72), using representatives of exponents from 0 through $p$ as there. Let $C_{\xi,t}$ be the sum of cusp columns at $\xi$ with the given coefficients. Write
$$
               H_t(Z)=\frac{F_t(Z)+\sum_\xi C_{\xi,t}(Z)}{1-Z^{p+1}}.
$$
This is a proper rational function. Its only possible poles are at the cube roots of unity, since the moment equations hold at all other $(p+1)$st roots. Near $\xi$ we have $1-Z^{p+1}\equiv1-Z/\xi\bmod (Z-\xi)^p$. The difference of the two reciprocals has order at least $p-2$. Each cusp pole has order at most $m+1<p-2$ by $p\ge m+26$. Hence
$$
             H_t=\sum_\xi\frac{C_{\xi,t}}{1-Z/\xi}
                         +\sum_\xi\frac{\lambda_{\xi,t}}{1-Z/\xi}
$$
for some scalars. Indeed subtracting the first sum leaves at most simple poles and no polynomial part.

Now expand at $Z=0$. In degrees below $p+1$ the original denominator of $H_t$ has no effect. The reflected columns start at exponent at least $p-2(h-1)-2t\ge m+8-2t$. Multiplying by $1-Z^3$ kills the unknown simple fractions in degrees at least three. Therefore we obtain the following necessary equations with only the first side of the sixth-root columns:
$$
 [Z^j](1-Z^3)
 \left(\sum_s a_s Z^s\Phi_{s+t}(Z)
        -\sum_\xi\frac{Z/\xi}{1-Z/\xi}C_{\xi,t}(Z)\right)=0,
 \quad 3\le j\le m+7-2t,\qquad t=-1,0,1 .                                   \tag{74}
$$
As before take $\Phi_{-1}=0$. We may include all $0\le s\le m+8$, even if the actual number of columns is smaller. Higher indices cannot occur in (74), since $\Phi_e$ has zero constant term for $e>0$. All entries use the rational series $G$ only through degree $m+10$, strictly below $p$.


## Reduction to integer matrices

Put $d=1+t-j\bmod3$ on each row of (74). The coefficient of a given cusp order $a$ is the same rational number for all three centers times $\xi^d$, after the scalar removal in (73). Thus it multiplies the mode
$$
                      \sum_{\xi^3=1}\xi^d x_{\xi,a}
$$
with $x_{\xi,a}$ the scaled coefficient, zero outside the allowed range. The three modes recover the three coefficients since three is invertible and the cube roots are distinct. Each sixth-root column belongs to a single group of rows because $j\equiv2s+t\bmod3$ on its support.

Run `python mixed.py` with python-flint and assertions enabled. The [program](mixed.py) makes the following checks over the integers.

1. For each $m=1,\ldots,46$ form the matrix of (74) with one common cusp column per order, omitting its mode factor. Clear column denominators, all supported below $p$. For the series $G$ use repeated integration of $z'=(1-z^3)/3$ starting with $z=V/3$. The first error degree increases by at least three per iteration since both series have order one.
2. For each of the three row groups take the row Hermite normal form with the sixth-root columns first. Keep the rows vanishing on all those columns. These are integer linear combinations of the original equations, even in characteristics where the sixth-root columns lose rank.
3. For each $B=0,\ldots,\lfloor m/2\rfloor$, let $A=m-B$. At orders up to $B$ allow **three independent modes**, one in each block. Above $B$ only the largest cusp can occur. Divide each block of equations by the corresponding mode scalar of this cusp and use a **single shared variable** per order from $B+1$ through $A$. Scalar division only rescales the independent variables at the smaller orders. This system permits every $0\le C\le B$, with no requirement to guess the size of $C$.
4. The second row Hermite form has positive diagonal entries in all $A+2B$ columns. The product of these entries has only prime factors less than $m+26$ in each case. Thus the equations force every mode to vanish for $p\ge m+26$.

This is a finite calculation for the integer matrices, with a conclusion independent of the characteristic in the indicated range. The [Lean file](Mixed.lean) checks the exponent gap, the precision bound, the paired binomial factors and inversion of the three modes. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Mixed.lean` from `notes/uniform-fermat/lean`. The row construction and the Hermite reductions are not formalized. Extending these integer rank bounds to arbitrary $m$, treating unbounded correction terms, and proving (70) for unbounded $p$ remain open.
