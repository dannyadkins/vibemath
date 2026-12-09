# Cuspidal descent on the permutation quotient at 29

Let $Y=F_{29}/S_3$ for $F_{29}:x^{29}+y^{29}+z^{29}=0$. The images of $(0:1:-1)$ and $(1:\omega:\omega^2)$, with $\omega^2+\omega+1=0$, are rational points $C_0,W_0$. The following proof draft gives a height bound for every other rational point on $Y$ and restrictions on quadratic points. It uses the regularity of 29 and requires no conjectural input. The deduction from number fields is a manuscript proof. Lean checks the polynomial identities and the finite-difference recurrence used for general exponents. Two Python certificates check the finite arithmetic.

**Height bound.** In the sum-one chart write $(1:B:C)=(d:b:c)$ in ordinary projective coordinates, where $d,b,c$ are relatively prime integers and $d>0$. Every noncentral rational point belongs to this chart. Its height $\max(d,|b|,|c|)$ exceeds $10^{4641}$ in the cusp disk at 29 and $10^{662}$ in the cube-root disk. If a quadratic closed point reduces to one point in each disk at 29, its quadratic field must split at $7,23,59,233$. Determining whether either kind of noncentral point exists remains open. These results apply to the quotient itself. Application to *all* points of degree six or twelve on the original Fermat curve uses the separate [classification hypothesis](higher-divisors.md).

## A power class determined at one prime

Let $K=\mathbb Q(\zeta_{29})$, let $K^+$ be its real subfield, and write $\eta_i=\zeta^i+\zeta^{-i}$ for $1\le i\le14$. For an unordered triple with elementary symmetric coordinates $s,b,c$ of weights $1,2,3$, set
$$
 H_e=\prod_{\{a,b'\}\subset\{x,y,z\}}(a^2+eab'+b'^2)
 =(e-2)(s^3c+b^3)+(sb)^2+(e^2-5e+4)sbc+(e-1)^3c^2 .
$$
The product runs over the three pairs of coordinate positions. Ratios have weight zero. With $R_C(e)=e-2$ and $R_W(e)=(e-1)^3$, their values at the two centers are the respective ratios of the $R$'s. For a rational effective divisor $D$ of degree one or two, label its geometric points by their disks $T(P)\in\{C,W\}$ at 29. These disks exhaust the curve over every local field of degree at most two. Apart from $C_0,W_0$, the line $s=0$ has residual polynomial irreducible of degree four in the quotient and contributes no such points. [Local coverage and quartic certificate](exponent-disks.md)

**Power assertion.** For all $i,j$ the following element belongs to $K^{+\times 29}$.
$$
 A_{ij}(D)=\prod_{P\in D}
 \frac{H_{\eta_i}(P)R_{T(P)}(\eta_j)}
      {H_{\eta_j}(P)R_{T(P)}(\eta_i)} .
$$
Points are included with their multiplicities. The product of point evaluations and the product of reference ratios separately lie in $K^+$. A zero cusp form would give an ordered triple $(0:1:-\zeta^k)$ up to scaling and permutation, $k\ne0\bmod29$. Its quotient field has degree fourteen, since two such triples are equivalent precisely for exponents equal up to sign.

**Away from 29.** Work over a field splitting the coordinate cubic after adjoining the degree-one or degree-two point. The resulting extensions over $K$ have ramification indices prime to 29, including their compositum for two conjugate cubics. Indeed on the sum-one chart each splitting group has order dividing six. The centers can be removed from $D$ at the outset because their normalized contribution is one. Scale the ordered coordinates locally so the minimum valuation is zero. At least two coordinates are units. For each pair $a,b'$ of units the 29 factors of $a^{29}+b'^{29}$ have distinct roots in $a/b'$ modulo the prime. At most one has positive valuation and their product is the negative 29th power of the remaining coordinate. A pair containing a nonunit gives only units. The factorization
$$
 a^2+\eta_i ab'+b'^2=(a+\zeta^i b')(a+\zeta^{-i}b')
$$
therefore gives valuations divisible by 29 for every ratio. Descent preserves this divisibility because the added ramification indices are prime to 29. The reference ratios are units away from 29. Indeed $2-\eta_i=(1-\zeta^i)(1-\zeta^{-i})$ and $\eta_i-1=\zeta^{-i}\Phi_6(\zeta^i)$ is a unit, as follows also from $(1+\zeta^{3i})/(1+\zeta^i)$.

**At 29.** Use the absolute valuation $v(29)=1$. For distinct indices, $v(\eta_i-2)=v(\eta_i-\eta_j)=1/14$ by factoring into cyclotomic differences. Every unit of the form $1+h$ with $v(h)>1+1/28$ is a 29th power in $K$ completed at 29, by logarithm, division by 29 and exponential. The [local coordinates](exponent-disks.md) give the expansions below. For a nonzero parameter $z$ in a ramified quadratic extension, $v(z)\ge1/2$. At a rational point or a point in an unramified quadratic extension, $v(z)\ge1$.

In the cusp chart take $b=1$, $z=s^2$, $c=su$. Then $u=1+O(z)$, since the normalized local equation at $z=0$ is $1-u$ and the extra term $z^{14}/29$ is $O(z)$ here. Put $L(e,u)=u(e-3)+u^2(e^2-e+1)$. Direct expansion gives
$$
 H_e/(e-2)=1+z^2u+zL(e,u)+z(1-u)^2/(e-2).
$$
Subtract the expressions at $\eta_i,\eta_j$ and divide by the one at $\eta_j$, which is $1+O(z)$. The resulting ratio is $1+z\ell_{ij}+E$, with $\ell_{ij}=L(\eta_i,1)-L(\eta_j,1)$ of valuation at least $1/14$. Replacing $u$ by $1$ in the difference of the two polynomials costs at least $2v(z)+1/14$. The last term costs at least $3v(z)-1/14$, and the denominator correction costs at least $2v(z)+1/14$. Each error exceeds $1+1/28$.

In the cube-root chart take $c=1$, $z=s^3$, $b=s^2u$. The normalized local equation gives $u=5+O(z)$, including its $z^9/29$ term. Here
$$
 H_e/(e-1)^3
 =1+z\frac{(e-2)+(e^2-5e+4)u}{(e-1)^3}
    +z^2\frac{(e-2)u^3+u^2}{(e-1)^3}.
$$
All denominators are units. The difference of either coefficient at $\eta_i,\eta_j$ is divisible by $\eta_i-\eta_j$, as is the difference of its coefficients as a polynomial in $u$. As above the ratio is $1+z\ell_{ij}+E$, now with $\ell_{ij}$ the difference of the linear coefficients evaluated at $u=5$, and $v(E)\ge2v(z)+1/14$. [Lean identities](CuspidalDescent.lean)

If $v(z)\ge1$, the linear term already has valuation above the required threshold. For a ramified quadratic pair the two conjugate points lie in the same disk, with parameters $z,z'$ of positive valuation. Their trace lies in $29\mathbb Z_{29}$. Multiply the two expansions, holding $\eta_i,\eta_j$ fixed. The sum of linear terms has valuation at least $1+1/14$, and their product has valuation at least $1+2/14$. This proves the local power assertion for $A_{ij}(D)$ in all cases.

**Global conclusion.** Adjoining a 29th root of $A_{ij}(D)$ to $K$ gives a cyclic extension of degree dividing 29. Away from 29 remove a uniformizer power to reduce to a unit, whose 29th root is unramified by separability in the residue field. At 29 the local power assertion makes the extension trivial. The imaginary field $K$ has class number prime to 29 because 29 is regular. Its Hilbert class field therefore rules out degree 29. A 29th power in $K$ lying in $K^+$ is a 29th power in $K^+$ by taking the degree-two norm and using $\gcd(2,29)=1$. This proves the assertion. Cuspidal functions and descent on Fermat Jacobians have a substantial prior literature. [Tzermias on explicit cuspidal functions](https://www.cambridge.org/core/journals/compositio-mathematica/article/explicit-rational-functions-on-fermat-curves-and-a-theorem-of-greenberg/325B25DC9ED904CD9569381B2EFF0C84) · [Shu on cyclotomic descent](https://arxiv.org/abs/1809.09285)

## Residue calculations and height

At a good prime $q$ compare the quotients of nonvanishing $H_{\eta_i}$ by raising to $(q^f-1)/29$ in a residue field containing the 29th roots of unity. At a pair multiply the values of the two point ratios, holding the $\eta_i$ fixed. For a quadratic residue place at a split cyclotomic prime this is the norm to $\mathbb F_q$. The local tests use only indices nonvanishing on the entire support, which suffices for necessary conditions. A change of homogeneous scaling affects all retained indices by the same factor.

For rational points the only reductions in the two classes at $q=7,23,53,83,107$ are $C_0,W_0$, respectively. The same holds at **all 84 primes** $q\equiv1\bmod29$ up to $20000$. At 103 the cube-root class also admits $(1:85:90)$. For effective divisors of degree two the full finite computations give the following numbers.

| $q$ | Effective residue divisors of degree two | Compatible with $2C_0$ | Compatible with $C_0+W_0$ | Compatible with $2W_0$ |
|---:|---:|---:|---:|---:|
| 7 | 57 | 1 | 1 | 1 |
| 23 | 553 | 1 | 1 | 3 |
| 59 | 3762 | 1 | 1 | 1 |
| 233 | 63328 | 1 | 1 | 1 |

All the references survive. A single quadratic place over $\mathbb Q_q$ can specialize only to one closed residue support, by properness; if that support is rational, the reduction is doubled. Hence the unique mixed reduction at each of the four primes forces splitting in the quadratic field.

For the enumeration the chart $s=1$ is covered by fixing $b$ and finding all roots of $N_{29}(1,b,c)$ in $c$. The axis $s=0$ consists of the two centers and the chart $(0:u:u)$ with $u\ne0$. At 7 and 23 use the power map to enumerate over $\mathbb F_{q^2}$. Taking 29th powers identifies the geometric quotient points defined over this field with those on the quotient of the line $x+y+z=0$. To see the inverse explicitly, represent a noncentral point over the base using $s=1$ or the mixed chart and split the coordinate cubic over $\mathbb F_{q^{12}}$. The power $m=29^{-1}\bmod(q^{12}-1)$ gives a coordinatewise inverse there. For the line quotient the noncentral orbit has coordinate cubic $T^3+uT-u$ and is determined by $u\in\mathbb F_{q^2}^{\times}$. Powering commutes with scaling and permutations, and the two central orbits are preserved. The program uses traces of powers in the cubic algebra to reconstruct the symmetric coordinates. At 59 and 233 it instead finds all roots directly over $\mathbb F_{q^2}$. [Residue certificate](cuspidal_descent.py)

Let $Q$ be 29 times the product of the five isolating order-seven primes above and the 84 split primes. For a cusp-class point reducing to $C_0$ at one of these $q\ne29$, choose ordered coordinates $(a,y,1)$ with $v_q(a)=k>0$ and $y\equiv-1$, in a local extension with $v_q(q)=1$. The Fermat equation gives $v_q(1+y)=29k$. Thus $v_q(s)=k$, $v_q(B)=v_q(C)=-2k$ and $v_q(d)=2k$. The identity
$$
 (B-C)/C=(a+y)(y+1)(1+a)/(ay)
$$
gives $v_q(b-c)=28k=14v_q(d)$. At 29 the corresponding valuation is $14v_{29}(d)-1$. Equality $B=C$ would factor the coordinate cubic as $(T-1)(T^2+B)$, whose roots have 29th powers summing to one. Hence $Q^{14}/29$ divides the nonzero integer $b-c$.

At a cube-root reduction normalize the symmetric coordinate $c=1$, so $s,b$ have positive valuation. The Newton polynomial starts with $29(5s^2-b)$ in weights $1,2$ on $s,b$, and all higher terms have larger weight. If $v(b)<2v(s)$ the $b$ term would be the unique lowest one for $q\ne29$. Consequently $u=b/s^2=B$ is integral. After division by $29s^2$, the equation is $5-u+O(s^3)=0$ at $q\ne29$, so $v_q(B-5)\ge v_q(1/C)=v_q(d)>0$. The [sharper equality at 29](README.md#a-local-restriction-on-the-remaining-sextic-equation) ensures $B\ne5$ and gives the same inequality there. Thus $Q^2$ divides the nonzero integer $b-5d$. With $H=\max(d,|b|,|c|)$, the two branches give $H\ge Q^{14}/58>10^{4641}$ and $H\ge Q^2/6>10^{662}$ respectively.

## A Frobenius restriction on denominators

For a rational noncentral point let $\sigma=sb/c$, with the elementary symmetric coordinates. If $q\nmid 6\cdot29$ is in the denominator of $\sigma-1$, the reduction is a nonstandard cusp $(0:1:-\bar\zeta^k)$ up to permutation. Indeed a pole requires one ordered coordinate of positive valuation in a primitive local scaling. The ratio of the other two is the negative of a 29th root of unity modulo $q$. At the standard cusp the calculation above makes $\sigma-1$ integral. Frobenius can only fix or invert the ratio, so $q\equiv\pm1\bmod29$.

Consider the split case $q\equiv1\bmod29$. Put $t_j=2-\eta_j$, with indices in $(\mathbb Z/29)^\times/\{\pm1\}$, and
$$
 L=K\big((t_j/t_1)^{1/29}:2\le j\le14\big).
$$
The classes of the thirteen units are independent modulo $K^{\times29}$. Reduction at the fourteen places represented by $\zeta\mapsto2^k\bmod233$, $1\le k\le14$, detects all thirteen dimensions. Explicitly, the matrix with entries $\log_2((t_{jk}/t_k)^8\bmod233)$, taking logs in the order-29 subgroup, has rank thirteen over $\mathbb F_{29}$. Kummer theory gives $[L:K]=29^{13}$. Ratios are permuted into ratios, so $L/\mathbb Q$ is Galois. It is unramified away from 29.

For a prime of $K$ over $q$, write $v_j$ for the discrete logarithm to base $\bar\zeta$ of $(t_j/t_1)^{(q-1)/29}\bmod q$, with $v_1=0$. This vector gives all the Kummer coordinates of Frobenius. At a pole of index $k$, the nonzero cusp factors for $j\ne k$ have a common multiplier times $\eta_k-\eta_j$, by the pole evaluation. The identities
$$
 (\eta_k-\eta_j)^2=t_{k+j}t_{k-j},\qquad
 (\eta_j-1)^2=t_{6j}t_j/(t_{3j}t_{2j})
$$
follow by expanding in $\zeta$ and by factoring $1+\zeta^{3j}$ and $1+\zeta^j$. Taking squares preserves the power-class test. The power assertion now requires the following expression to be independent of $j\ne k$, according to the disk.
$$
 \begin{array}{ll}
 C_0: & v_{k+j}+v_{k-j}-2v_j,\\
 W_0: & v_{k+j}+v_{k-j}-3(v_{6j}+v_j-v_{3j}-v_{2j}).
 \end{array}
$$
The common normalization at $t_1$ drops out when two expressions are subtracted. The twelve differences have rank twelve for each $k$ in both cases. In the cusp class all fourteen kernels are the same line, spanned by $v_j=j^2-1$. In the cube-root class there are fourteen distinct lines, all distinct from the cusp line. [Exact rank and kernel certificate](cuspidal_poles.py)

The resulting sets of vectors are stable under conjugation in $\operatorname{Gal}(L/\mathbb Q)$. Changing $\zeta$ permutes the indices by a unit modulo 29, recenters at the new index one, and changes the logarithm base by a common scalar; these operations preserve the appropriate union of lines and permute the pole indices. Kummer conjugation acts trivially on the abelian subgroup over $K$. Chebotarev therefore gives relative densities $29/29^{13}$ in the cusp class, $393/29^{13}$ in the cube-root class, and $421/29^{13}$ for their union, among primes $q\equiv1\bmod29$. These are densities of primes passing the necessary test. Existence of a point with such a denominator remains a separate question.

## What extends to every regular exponent

Let $p\ge11$ be regular, put $g=(p-1)/2$, and define $K,K^+,\eta_i,t_i,H_i$ as above with $p$ in place of 29. Suppose each geometric point of a rational effective divisor of degree at most two on $Y_p$ belongs to one of the two standard disks at $p$. The same normalized product $A_{ij}(D)$ is then a $p$th power in $K^+$. At some exponents there can be other disks, so the location hypothesis matters.

Away from $p$ the same factorization and coprime ramification argument works. At $p$ use $v(p)=1$ and put $\delta=2/(p-1)$. The differences of the $\eta_i$ have valuation $\delta$, as do the $\eta_i-2$. The local threshold is $1+\delta/2$. In the cusp chart the integral parameter satisfies $u=1+O(z)$ because $z^g/p=O(z)$ for $v(z)\ge1/2$. The error bounds are $2v(z)+\delta$ and $3v(z)-\delta$, both strictly above threshold. In the cube-root chart the chart for $p=6h+5$ gives $u=h+1+O(z)$, since $z^{2h+1}/p=O(z)$ for $h\ge1$. For $p=6h+1$ the chart uses $z=b^3$, $s=b^2u$, $u=-h+O(z)$, since $z^{4h}u^p/p=O(z)$. When $c=1$ the polynomial $H_e(s,b,1)$ is symmetric in $s,b$, so both parametrizations yield exactly the same expansion with the appropriate constant in place of 5. The error bound there is $2v(z)+\delta$. The trace of the two conjugate parameters in a ramified quadratic extension lies in $p\mathbb Z_p$ and $1+2\delta>1+\delta/2$. This proves the local power assertion. Regularity globalizes it as before. [Local chart equations](exponent-disks.md)

**Uniform denominator restriction.** For a noncentral rational point in the cusp disk at $p$, the possible denominator primes $q\equiv1\bmod p$ of $\sigma-1$ must split completely in a fixed Galois extension of $K$ of degree $p^{(p-5)/2}$. Among such split cyclotomic primes the necessary test has relative density exactly $p^{-(p-5)/2}$.

Indeed the $g-1$ units $t_j/t_1$ are independent modulo $p$th powers. They are squares of the usual real circular units obtained by multiplying $(1-\zeta^j)/(1-\zeta)$ by a suitable $p$th root of unity. These $g-1$ units before squaring generate the real circular units modulo sign. Their index in the full real units is the plus class number, prime to $p$ by regularity, since extension followed by norm for $K/K^+$ is squaring on ideal classes. Squaring has index prime to $p$, and a $p$th power in $K$ descends to $K^+$ by the degree-two norm. Kummer theory now gives a Galois group of dimension $g-1$. [Circular units at prime conductor and the class-number formula](https://www.labmath.uqam.ca/~annales/volumes/28-12/PDF/121-136.pdf)

At a pole of index $k$ the cusp test says $v_{k+j}+v_{k-j}-2v_j$ is constant for all $j\notin\{0,k,-k\}$, using even indices $v_{-j}=v_j$ and $v_1=0$. Extend the residues to a function on the nonzero elements of $\mathbb F_p$. The sequence $f(m)=v_{km}$, $1\le m\le p-1$, has constant second differences at *every* internal index $2\le m\le p-2$. Subtract a quadratic with the same second difference. The remaining sequence is affine by recurrence from its first two values. Thus $f$ is given by one quadratic on this whole interval. Evenness forces its linear coefficient to vanish; normalizing $v_1=0$ leaves exactly the line $v_j=a(j^2-1)$. Conversely every such vector satisfies the pole test for every $k$. This line is stable under the index permutation, recentering and change of scalar induced by $\operatorname{Gal}(K/\mathbb Q)$. Its fixed field in the Kummer extension has the asserted degree. The density follows by Chebotarev. The conclusion constrains one class of denominator primes; by itself it gives no contradiction for a global point.

## Why the fixed sieve eventually admits extra points

For exponent 29 there is also an upper limit on how far complete isolation can persist. Put $N=29^{13}$. For **every** prime $q\equiv1\bmod29$ with $\sqrt q>114N$, each of the two classes has a noncentral rational residue satisfying *all* the power tests above. This observation limits the strategy of proving global exhaustion by finding infinitely many isolating split primes with these same functions.

Work directly over $\mathbb F_q$. The quotient is smooth of genus 56. For the genus, the Fermat curve has genus 378. Each transposition fixes the 29 points on its fixed line and one cusp on its other eigenspace. Each of the two three-cycles fixes the two cube-root points. The tame Riemann–Hurwitz formula gives $2\cdot378-2=6(2g_Y-2)+3\cdot30+2\cdot2$. The divisor of $H_{\eta_i}/H_{\eta_1}$ on $Y$ is $29(P_i-P_1)$ for $i\ne1$, where $P_i$ is the nonstandard cusp of index $i$. Indeed, on the ordered curve each of the six distinct linear factors cuts one cusp with multiplicity 29. Those six points form a free permutation orbit. This argument remains valid in the stated residue characteristic.

In either class adjoin 29th roots of the thirteen ratios after normalizing each by its value at the reference center. All divisors are divisible by 29, so the normalized cover is unramified everywhere. Locally this follows by removing a uniformizer power and adjoining the 29th root of a unit, which is étale. The fiber over the reference has a rational lift by setting each root to one. The smooth connected component through that lift is geometrically connected over $\mathbb F_q$ and of degree $n\le N$ over $Y$. Its genus is $1+55n$ by Riemann–Hurwitz. The Hasse–Weil lower bound gives at least $q+1-2(1+55n)\sqrt q$ rational points upstairs. For $\sqrt q>114N$ this exceeds $16n$. The fourteen nonstandard cusps and two centers have at most $16n$ preimages altogether. A remaining rational point therefore maps to a new compatible residue where all thirteen ratios are defined and nonzero.

## Replaying the certificates

Run the following in this directory with python-flint installed.

~~~sh
python cuspidal_descent.py
python cuspidal_poles.py
~~~

In the pinned Lean project under ../thirteen/lean, run the following.

~~~sh
lake env lean ../../twentynine/CuspidalDescent.lean
~~~
