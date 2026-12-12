# The first three logarithm equations as rational functions

**Research draft.** For regular primes $p\ge 11$ the three equations from [the logarithm calculation](README.md) extend to every $1\le r\le p-2$. This gives the following uniform result for divisors specializing to the five standard points. Write $d=p-8$ for $p\equiv1\bmod 6$ and $d=p-6$ for $p\equiv5\bmod 6$.

Suppose a rational effective divisor on $X^p+Y^p+Z^p=0$ of degree at most $d$ specializes only to the three cusps and the two sixth-root points. Write $h$ for the common multiplicity at each sixth root. In either of the following cases, the divisor is supported on those very five points in characteristic zero.

* $p\equiv 1\bmod6$.
* $p\equiv 5\bmod6$ and $h\le4$.

The [next two equations](bernoulli.md#more-nonsplit-clusters) extend the second case through $h=9$. The proof assumes the depth and disk arguments of [the first calculation](README.md), which require independent review. It uses no numerical rank hypotheses. The same conclusion holds whenever the three equations are available for all quotients and the two sixth-root multiplicities agree. At regular primes equality of these multiplicities follows from [specialization symmetry](../cyclotomic-reduction/exponent-orbits.md).

## All quotient parameters at regular primes

Use the same notation $P=p-1=2g$, $F=\mathbb Q_p(\zeta_p)$, $\pi^P=-p$, $f(t)=t(1-t)^r$, $t_*=1/(1+r)$, $I_r,b_i,h_i,C_i,\eta_i$ as in [the local construction](README.md#local-classes-with-prescribed-leading-logarithms). In this note $u$ will mean the **residue of $t_*$**. The extra case is $f(t_*)^p\equiv f(t_*)\bmod p^2$. There is then a unit $v_0\in\mathbb Q_p$ with $v_0^p=f(t_*)$. Indeed after division by the Teichmüller lift the unit belongs to $1+p^2\mathbb Z_p$, so we can divide its logarithm by $p$.

For $-1\le k\le g-2$ use $t=t_*+\pi^{P-k}T$ on $|T|\le1$. Here $v_\pi(\pi)=1$. Since $f'(t_*)=0$, the function $f(t)/f(t_*)-1$ has coefficients of valuation at least $2(P-k)$. We have an analytic graph
$$
 v=v_0\exp\left(p^{-1}\log(f(t)/f(t_*))\right)
$$
since $P-2k\ge4$. In the pullback of $\eta_i$ the factor $\pi^{P-k}/p=-\pi^{-k}$ multiplies
$$
 \frac{v^i(1-t)^{-h_i}}{t(1-t)} .
$$
Its constant factor reduces to $C_i/(u(1-u))$, using $v_0\equiv f(t_*)\bmod\pi$. In the original $T$ the degree $j\ge2$ coefficient of the $i/p$ power of $f(t)/f(t_*)$ has valuation at least
$$
 j(P-k)-\lfloor j/2\rfloor P-Pv_p(\lfloor j/2\rfloor!) .
$$
This follows by the binomial expansion since its argument minus one starts in degree two. This lower bound is at least $3j/2$. The other varying factors have coefficient valuations at least $j(P-k)$ in degree $j$. Thus the bound $3j/2$ holds for the full factor in positive degree. It suffices after integration since $Pv_p(j+1)\le j$. Thus the integral from zero to one has the same leading term as its constant integrand.

Project the point difference to character $\chi^{-k}$. Its logarithm still has leading vector a common nonzero scalar times $\pi^{-k}(C_i)_i$. The ratio of the two evaluations of $1-t$ is $1-\pi^{P-k}/(1-t_*)$. For $k=-1,0,1$ the nonzero power class at that depth survives projection by the [same unit calculation](README.md#local-classes-with-prescribed-leading-logarithms). This gives exactly the local inputs for the [three equations](README.md#the-three-linear-constraints). The fourth-kernel field and first descent used for the regular-prime depth obstruction there apply also in this case. In particular the untwisted list in [Shu, Theorem 4.16](https://arxiv.org/pdf/1809.09285#page=35) has no character $1,0,-1$ for these quotients. The change of local parameter here concerns the three leading equations only.

## A binomial identity

For $i\in I_r$ put $a=i$, $b=b_i$ and $c=p-a-b$. Define
$$
 \lambda_i=\prod_{j\in I_r,\ j\ne i}(1-i/j)^{-1}.
$$
Then, over $\mathbb F_p$,
$$
 \lambda_i=\frac{a^a b^b c^c}{a!\,b!\,c!},\qquad
 \frac{\lambda_i}{C_i}=-\binom{a+b}{a}. \tag{20}
$$

To prove this, write $[s]$ for the integer representative of a nonzero residue from 1 to $p-1$. For nonzero $j$ the indicator of $I_r$ is
$$
 2-\frac{[j]+[rj]+[-(1+r)j]}p.
$$
Raise the product for $\lambda_i$ to the power $p$. The constant part drops out since $\prod_{j\ne0,i}(1-i/j)=-1$. Changing variables by each of the three multipliers gives $\lambda_i=D(a)D(b)D(c)$, where
$$
 D(a)=\prod_{1\le h<p,\ h\ne a}(1-a/h)^h
     =\frac{a^a(-1)^a}{(-a)^p\prod_{p-a<l<p}l}
     =\frac{a^a}{a!}.
$$
For the middle equality use $l=[h-a]$ in the numerator, so the exponent on $l$ is $l+a$ below $p-a$ and $l+a-p$ above. The second part of (20) now follows from $u=-a/c$, $1-u=-b/c$ and Wilson's theorem.

Set $q=a+b$. Multiplying each input digit $z_i$ by $i/C_i$ turns the interpolation exponents $-1,0,1,\ldots$ into $0,1,2,\ldots$. The first three coefficients of the $i$th Lagrange polynomial are those of
$$
 \lambda_i\,\prod_{j\in I_r}(1-T/j)/(1-T/i).
$$
The series common to all columns has constant term one. Removing it, applying (20) and using $i=uq$ gives three equivalent equations
$$
                  \sum_{i\in I_r}q^t\binom qa z_i=0,\qquad t=-1,0,1. \tag{21}
$$
In particular $u$ now runs through $\mathbb F_p\setminus\{0,1\}$.


## The five sets of columns

We use [the common digit calculation](README.md#a-single-system-for-all-conjugates) for the difference from the centers at the first nonzero level. The cusp columns in (21), in the same cyclic chart conventions and with the index named for its vanishing coordinate, are
$$
 \begin{aligned}
 X_a(u)&=(a/u)^t\binom{a/u}a,\\
 Y_b(u)&=(-1)^{p-b}(b/(1-u))^t\binom{b/(1-u)}b,\\
 Z_c(u)&=-(-c)^t\binom{c-1-cu}{c-1}.
 \end{aligned} \tag{22}
$$
Here binomials with variable top are polynomials. For instance at the first cusp the binomial vanishes when $a+[ra]>p$ since the upper argument reduces to an integer below $a$. At the last cusp $a=[-cu]$, and the sign $(-1)^{p-a}$ multiplies $\binom{p-c}a$, giving the last expression, again zero for an absent column. Thus for $t=0$ the three columns have unique poles at $0,1,\infty$ of orders $a,b,c-1$, reading order zero as a nonzero constant. For $t=-1$ these orders are $a-1,b-1,c-1$. In all cases the leading coefficients are nonzero.

Put the largest cusp first. A correction at the first cusp multiplies $X_a$ by $(a(1-u)/u)^j$ up to a constant. If $m$ is the largest index with a coefficient of valuation one, then [the correction bound (3)](README.md#at-a-cusp) gives
$$
                     a+j\le m-j(p-m-1)<m .
$$
Thus if corrections are present they cannot affect the highest pole there for either of these rows. If that pole is excluded, the nonzero digit at $m$ already gives a contradiction.

For the other two centers introduce
$$
 B_e(x;u)=\sum_{i\in I_r} q^e\binom qa x^a(1-x)^b.
$$
On specializing $u$ to an allowed field element this is a polynomial in $x$. It satisfies
$$
 B_0=\frac{u-x^p}{u-x}-1,\qquad
 B_{e+1}=\frac{x(1-x)}{u-x}\frac{dB_e}{dx},\qquad
 B_{-1}=\sum_{j=1}^{p-1}\frac{x^j}{j}. \tag{23}
$$
The derivative identity follows termwise from $a=uq$. For the first identity start with $(1-X-Y)^{p-1}$, whose coefficients in degrees $q<p$ are $\binom qa$. Project to $a=uq$ by applying $1-((1-u)X\partial_X-uY\partial_Y)^{p-1}$. At $(X,Y)=(x,1-x)$ the only surviving differentiations hit every factor exactly once. Wilson's theorem gives $(u-x)^{p-1}$, including the constant column one, and $u^p=u$. This proves the first formula. Integrating $B_{-1}'=(x-x^p)/(x(1-x))$ and using degree below $p$ proves the last one. In particular $B_{-1}$ vanishes at each sixth root by the binomial theorem.

In computing poles, use the **rational expression** on the right of (23) before evaluation at $x=w$. Use the first formula followed by the recurrence for positive $e$. For $1\le e\le g-1$ the result has the form
$$
 B_e=(u-x^p)\left(\frac{(2e-1)!![x(1-x)]^e}{(u-x)^{2e+1}}+
                  \sum_{j=e+2}^{2e}\frac{b_{ej}(x)}{(u-x)^j}\right).
$$
Indeed $B_1=(u-x^p)x(1-x)/(u-x)^3$ and the recurrence gives the indicated leading coefficient and denominator range. In particular $B_e=O(u^{-e-1})$ at infinity for $e\ge1$, and $B_0=O(1/u)$.

In [the two sixth-root columns (4)](README.md#at-a-sixth-root-point) work in the geometric basis, with $w$ a root of $w^2-w+1=0$ and $y=1-w$. After absorbing the nonzero constant $y^{-p}$, change the order-$s+1$ binomial basis to powers $(a+b\alpha)^s$ for $0\le s<h$. This is a triangular change with diagonal units independent of $u$ and $t$. Since $\alpha=-w^p/y^p$, the resulting column up to another nonzero scalar is
$$
                        (u-w^p)^s B_{s+t}(w;u). \tag{24}
$$
We evaluate this formula away from $u=w$. All needed $e=s+t$ are within the stated range. These columns have no pole at infinity. For $s+t\ge1$ the only pole is at $w$, of exact order $s+2t$ in the split case $w^p=w$ and $2(s+t)+1$ in the nonsplit case, provided the indicated order is positive. For $s+t=0$ the column is zero in the split case and has a simple pole at $w$ otherwise. For $s=0,t=-1$ the column is zero.

## The pole count

Write $s_X,s_Y,s_Z$ for the sizes of the cusp clusters. Thus $s_X+s_Y+s_Z+2h\le d$. All columns are considered over the algebraic closure of the residue field. A nonzero rational function cannot vanish at more distinct regular arguments than its total pole order.

**Split case.** Take $t=0$. The sum of the pole bounds is at most
$$
 s_X+s_Y+\max(s_Z-1,0)+2\max(h-1,0)\le d<p-4 .
$$
There are $p-4$ available arguments even after omitting the two sixth roots. Hence this sum of columns is identically zero. At each point distinct positive orders force the corresponding coefficients to be zero, starting with the largest order. The correction case contradicts the compulsory pole at $m$ and so can be discarded. The constant $Z_1$ is then forced to have zero coefficient as well. Only the two columns at $s=0$ can remain. At $t=1$ they have double poles at the two different sixth roots. Since $4<p-4$, the same argument kills both.

**Nonsplit case with $h\le4$.** At $t=-1$ the total pole order is at most
$$
 \sum_{A=X,Y,Z}\max(s_A-1,0)+2\max(2h-3,0)<p-2 .
$$
For $h\ge2$ use $d+2h-6\le p-4$, and for $h\le1$ use $d$. All $p-2$ arguments are available. The same descending argument rules out corrections and kills all but index one at each cusp and $s=0$ at each sixth root. Now use $t=0$. The possible poles are simple at $0,1$ and the two sixth roots, so their sum of orders is at most four. Again all coefficients are forced to vanish, including that of the remaining constant.

In either case the [Newton congruences](README.md#a-single-system-for-all-conjugates) contradict the choice of the first nonzero level. This proves the stated implication. At $p\equiv5\bmod6$ the same argument works whenever the displayed nonsplit pole bound is below $p-2$. For large sixth-root multiplicities it can exceed the number of arguments. This argument by itself also leaves the nonstandard specialization blocks open.


## Checks

[Poles.lean](Poles.lean) proves the degree-to-identity and triangular elimination arguments for cleared polynomial columns with separating linear functionals. To use them, clear every possible finite pole to the stated order. For a pole at $v$ with budget $b$ and actual order $j$, the functional reads the coefficient of $(u-v)^{b-j}$ in the numerator. For infinity it reads the coefficient in degree equal to the total denominator degree plus $j$. The file also verifies both pole budgets, the strict drop for corrections and the estimate for the binomial series given the factorial loss. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Poles.lean` in `notes/uniform-fermat/lean`.

Run `python poles.py` with python-flint in this directory. It checks (20), the three cusp binomials, the polynomial recurrence and the change to sixth-root powers for every parameter at twelve sample primes, including both splitting types. The rational function derivation, the local construction and the passage from global points to the sampled columns are manuscript arguments.
