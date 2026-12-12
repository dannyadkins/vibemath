# Cyclotomic restrictions on the reduction of a Fermat point

Let $F_p:X^p+Y^p+Z^p=0$ with $p\ge11$ prime. Fix an embedding of $\overline{\mathbb Q}$ into $\overline{\mathbb Q}_p$. Reduce every conjugate of a closed torus point after local projective scaling and keep multiplicities. The resulting divisor lies on the line $X+Y+Z=0$ in characteristic $p$.

* The [high coefficient test](../exponent-logarithms/irregular-table.md) gives permutation symmetry through degree $p-1$ at every prime $11\le p<2^{31}$ using the Hart–Harvey–Ong irregular indices.
* The [single missing character argument](../exponent-logarithms/irregular-index.md) gives permutation invariance through degree $p-1$ at every prime with exactly one irregular index.
* The [irregular-exponent proof](irregular-symmetry.md) recovers permutation invariance throughout degrees up to $p-1$ for every prime from 11 through 1013, and through degree $\min(64,p-1)$ for $11\le p<2^{31}$. It gives exact minima for points with a nonstandard reduction at three irregular exponents.
* For a regular prime the [full-range argument](exponent-orbits.md) proves invariance of the noncuspidal part of the reduced divisor under every coordinate permutation for $d\le p-1$, including rational effective divisors. The shorter argument below gives the earlier range $2(d+1)<p$.
* For a quadratic point, assume at least two of $B_{p-3},B_{p-5},B_{p-7}$ have numerator prime to $p$, where $B_n$ is the Bernoulli number. Then either both conjugates reduce to cusps, or their reductions are exactly $(\omega:\omega^2:1)$ and $(\omega^2:\omega:1)$, where $\omega$ has order three. In the latter case $p$ is unramified in the quadratic field and splits there exactly when $p\equiv1\bmod3$. This covers every prime exponent below $2^{31}$ by the calculation below.

These are necessary conditions on characteristic-zero points. In particular, a non-torsion point could still reduce to a torsion point. The argument is independent of the uniform $abc$ assumptions.

## A norm in the fixed cyclotomic field

Write $M=\mathbb Q(\zeta_p)$ and use $x=X/Z,y=Y/Z$. For the $d$ conjugates form the primitive rational polynomial $Q(T)$ proportional to $\prod_i(x_i+Ty_i)$, with integer coefficients of gcd one. For a pointwise product over several Galois orbits use the same primitive normalization. The element
$$
A=Q(\zeta_p)/Q(\zeta_p^{-1})\in M^\times
$$
generates a $p$th power fractional ideal if $d<p$. To see this, work in the compositum with the splitting field of the conjugates. At each finite place away from $p$, locally normalize a triple to minimum valuation zero. At least two coordinates are units. If one of $x,y$ in this local homogeneous normalization is a nonunit, every $X+\zeta_p^j Y$ is a unit. If both are units, their $p$ factors have distinct residue roots, so at most one has positive valuation. The product of the factors is $-Z^p$. Thus every valuation of the quotient of any two factors is divisible by $p$. Taking the product over conjugates preserves this property. Descent to $M$ preserves it too because the extra ramification index divides $d!$, prime to $p$. At the unique place above $p$, numerator and denominator are conjugate and have equal valuation.

The reduction of the primitive $Q$ is proportional to the product of the locally normalized linear factors of the reduced pairs. Each pair has at least one unit, so its linear polynomial has Gauss norm one. Multiplicativity of the Gauss norm makes the proportionality factor a unit. This works also when one or both end coefficients disappear in reduction.

For regular $p$ the class number of $M$ is prime to $p$, so $A=u\beta^p$ for a global unit $u$. The unit $u/\bar u$ has absolute value one at every complex embedding and is a root of unity. Since $\bar A=A^{-1}$, the class of $A^2$ modulo $p$th powers is therefore a root of unity. Squaring is bijective in this quotient, giving $A=\zeta_p^k\gamma^p$. The element $\gamma$ is a unit at $p$. Modulo $p$, the $p$th power of any such local unit is a nonzero scalar in $\mathbb F_p$, by Frobenius on $\mathbb F_p[T]/(T-1)^{p-1}$. Hence
$$
Q(T)=c T^kQ(T^{-1})\quad\bmod\Phi_p(T),\qquad c\in\mathbb F_p^\times.
$$
Here and below $Q$ in a residue ring means its reduction.

Reduce exponents modulo $p$. The coefficient difference of these two expressions is constant on $\mathbb Z/p$, since the kernel of $\mathbb F_p[T]/(T^p-1)\to\mathbb F_p[T]/\Phi_p$ is spanned by $1+\cdots+T^{p-1}$. The combined support has size at most $2(d+1)<p$. The constant is consequently zero. If $l,u$ are the least and greatest indices of a nonzero coefficient, reflection preserves the support and its center satisfies $k=l+u\bmod p$. Indeed after subtracting $l$ from all indices the support contains $0,u-l$ and lies in $[0,u-l]$, an interval of length less than $p/2$. Its reflected endpoints can both lie there only when the shifted reflection takes zero to $u-l$.

Consequently the nonzero finite roots are invariant under inversion, with multiplicities. On the residual Fermat line the coordinate $-X/Y$ identifies the transposition of $X,Y$ with inversion. Its zero and pole are cusps, as is the fixed point with $Z=0$. Applying the argument to the other coordinate pairs proves the permutation assertion. A noncuspidal orbit on the line has size six except for the three equal-coordinate points (orbit of size three) and the two primitive cube-root points (orbit of size two). The equal-coordinate reductions are impossible when $p^2\nmid2^{p-1}-1$ and $d<p-1$: in an affine unit chart, $S=X+Y+Z$ reduces to zero and substituting $Z=S-X-Y$ and dividing the Fermat equation by $p$ gives $((X+Y)^p-X^p-Y^p)/p=0$ in the residue field. At $X=Y=1$ this is $(2^p-2)/p$.

## Character tests at irregular primes

For odd $3\le j\le p-2$ with $p\nmid B_{p-j}$ (numerators understood), the $\omega_{\rm cyc}^j$-component of the group of $p$-virtual units of $M$ modulo $p$th powers is zero. Indeed taking the $p$th root of the principal ideal gives the usual exact sequence from global units modulo $p$th powers to virtual units modulo $p$th powers and then to $\operatorname{Cl}(M)[p]$. The odd parts of the global units are supported only at the cyclotomic character, by the unit argument above. Herbrand's theorem kills the indicated character in the class group. Its criterion stated for $\operatorname{Cl}(M)/p$ also gives vanishing on $\operatorname{Cl}(M)[p]$: apply the lifted character idempotent to the finite $p$-primary group and use Nakayama. [Ribet, introduction and (1.1)](https://math.berkeley.edu/~ribet/Articles/invent_34.pdf)

Take a chosen coordinate pair for which all the reduced linear factors have nonzero value at $T=1$, allowing a coordinate of that pair to vanish. In $\mathbb F_p[h]/h^{j+1}$ substitute $T=\exp(h)$, using truncated exponential and logarithm. This is defined on the cyclotomic local ring since $j+1\le p-1$. For a unit the coefficient of $h^j$ in its logarithm after division by its constant term is additive on products, vanishes on $p$th powers, and transforms by the $j$th character under $T\mapsto T^a$. The vanishing just proved applies to $A$: apply the character idempotent to $A$ using integer exponent representatives, obtaining a $p$th power which is still a unit at $p$. For odd $j$ the coefficient on $A$ is twice that on $Q(\exp h)$. Thus
$$
\sum_i K_j(t_i)=0,\qquad
t_i=Y_i/(X_i+Y_i),\quad K_1(T)=T,\quad K_{j+1}(T)=T(1-T)K_j'(T).
$$
Indeed the $j$th derivative of $\log(1-t+t\exp h)$ at zero is $K_j(t)$, by the chain rule applied to $t\exp h/(1-t+t\exp h)$. All these operations are in degrees $<p$.

Suppose now $d=2$. If precisely one reduction is a cusp, permute it to $X=0$. In the $X/(X+Y)$ and $X/(X+Z)$ charts it contributes zero to $K_3$. The other point is a torus point, so the two remaining $K_3$ values can vanish only when $X=Y$ and $X=Z$, since $K_3(T)=T(1-T)(1-2T)$. This contradicts $X+Y+Z=0$.

If both points are torus points, write $u,v$ for their parameters in one chart, $a=u+v$ and $b=uv$. The other charts include $1/u,1/v$ and $1/(1-u),1/(1-v)$, up to replacement of a parameter by its complement. Odd moments of order at least three change sign under complementation. Clearing denominators in the three third moments gives
$$
(a-1)(2a^2-a-6b)=0,\quad (b-a)((a+6)b-2a^2)=0,\quad
(b-1)((a-8)b+a^2+a)=0 .
$$
If $a\ne1$ and $b\ne a$, adding the two vanishing second factors gives $a(b-1)=0$. The possibility $a=0$ would give $b=0$. Thus one of the three charts has sum one. In that chart the inverse third moment gives $(b-1)(7b-2)=0$. If $b=2/7$, the inverse fifth moment is $-210$, which is nonzero at $p\ge11$. This leaves $a=b=1$, so the parameters are precisely the roots of $T^2-T+1$. Undoing the chart change gives the two cube-root points. Their distinctness rules out ramification in the quadratic field. Frobenius exchanges them exactly when $p\equiv2\bmod3$. [Lean checks of the three chart identities and elimination](QuadraticMoments.lean)

There is also a splitting restriction from the third character alone. In a unit-sum chart its only possible products are $1$ and $2/7$. The discriminants of the two parameter quadratics are $-3$ and $-1/7$, both nonzero for $p\ge11$. Thus if $p\nmid\operatorname{num}(B_{p-3})$ and the quadratic point has any noncuspidal reduction, then $p$ is unramified in its field and has the splitting type of either $\mathbb Q(\sqrt{-3})$ or $\mathbb Q(\sqrt{-7})$ there. The chart transformations are defined over the prime field, so they preserve the splitting type.

## Any two of the third, fifth and seventh moments

The third and fifth moments suffice by the preceding algebra. For the other two pairs there is a finite integral certificate covering all characteristics. For the six equations $E_i(a,b)$ obtained by clearing the chart denominators, put $R_i=\operatorname{Res}_b(E_1,E_i)$ for $i>1$. They are divisible in $\mathbb Z[a]$ by $h=a(a-2)(a-1)^m$, with $m=2$ for moments $(3,7)$ and $m=4$ for $(5,7)$. Take the integer gcd of the pairwise resultants of the polynomials $R_i/h$. It is nonzero. Outside its prime divisors every solution must have $a\in\{0,1,2\}$. At each such $a$ apply the same calculation directly to the equations in $b$ after dividing by $b$ at $a=0$ and by $b-1$ at $a=1,2$. This leaves $(1,1)$ as the only possibility away from the chart poles. The mixed case uses the same resultant test on the two moments in both cusp charts, after division by their common factor $t$.

The verifier factors the resulting integers and solves the original systems over $\mathbb F_p$ at every exceptional prime $p\ge11$. At 23 for the pair $(3,7)$, and at 239 and 196087 for $(5,7)$, it instead verifies that both the third and fifth characters are available. It does so using $\sum_{a=1}^{p-1} a^{p-j}\equiv p B_{p-j}\pmod{p^2}$ for $j=3,5$, by Faulhaber's formula since $p-j<p-1$. This proves the quadratic criterion for primes of arbitrary size, including irregular primes. Run `gp -fq two_characters.gp` in this directory. [Integral elimination certificate](two_characters.gp)

## All prime exponents below $2^{31}$

For every prime $11\le p<2^{31}$, a quadratic torus point must reduce either entirely to cusps or to the standard pair of cube-root points, with the splitting consequence above. This finite-range assertion uses the published computation of irregular pairs by Hart, Harvey and Ong. Among the 105,097,564 odd-prime records only $16843,2124679$ have the irregular index $p-3$, and only $37,325669433$ have the irregular index $p-5$. At each of these four primes $p-7$ is regular as an index. [Published computation](https://doi.org/10.1090/mcom/3211) · [Authors' compressed data](https://web.maths.unsw.edu.au/~davidharvey/research/twobillion.tar.bz2)

For the four exceptions use the seventh moment together with the available third or fifth one. The unordered pair of residues is Frobenius stable, so its symmetric functions $a,b$ belong to $\mathbb F_p$ even when the points themselves are conjugate over $\mathbb F_{p^2}$. For each moment the certificate forms the two-root Newton sum in all three charts. It eliminates $b$ by taking the gcd of the resultants of the first equation with all the others. For every residual root $a\in\mathbb F_p$ it specializes the original equations and tests the common roots $b\in\mathbb F_p$. After removing the poles $b(1-a+b)=0$ the unique solution in all four computations is $(1,1)$. For a mixed pair the one torus residue is itself Frobenius fixed. Its two moment values in the charts taking the cusp to zero would both vanish. Their gcd has no admissible root. This proves the same alternatives at the exceptions.

Download the authors' archive and run the following from this directory. The Python verifier streams the index table, checks the record count and compares its MD5 to the authors' published digest. The archive used here has SHA-256 `5f65daf864e58adf3a7eaceed7a0fc6443de5250b607700d93b95c4d9206f5ca`. The independent PARI/GP calculation verifies the four eliminations.

```sh
python3 check_table.py /path/to/twobillion.tar.bz2
gp -fq check_exceptions.gp
```

The global step still needed is to exclude a characteristic-zero point in each of the permitted residue disks other than the known points. A finite-field calculation at the exponent alone allows such lifts locally.
