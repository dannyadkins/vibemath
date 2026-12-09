# The first plane equation in degrees sixteen and eighteen at 29

Assume $\mathbb Q(2^{1/29})$ has odd class number. Write $C_k$ for the cusp where coordinate $k$ vanishes and $W$ for the standard quadratic pair. A degree-16 closed point can lie on a rational cubic or conic **only if its whole reduction at each of $2,29,59$ is $16C_k$, with the same cusp at all three primes**. In all other surviving degree-16 binary disks the least degree of a rational plane equation through the point is exactly four.

For a degree-18 closed point on a rational conic the reductions at those three primes must likewise all be the same divisor. They are $18C_k$, $16C_k+W$, or $16C_k+C_i+C_j$, where the fixed-coordinate transposition exchanges $i,j$. In 45 further degree-18 binary disks the least plane-equation degree is exactly five.

## The tests at two and 59

Use the [character test](../cyclotomic-reduction/cusp-character.md) with the ordered standard reduction at 29 and 59. For each binary disk it gives the eligible ordered patterns $a(C_i+C_j)+2mC_k+bW$. If a homogeneous rational degree-$h$ form contains the orbit, clear denominators to a primitive form. Its reductions at both good primes are nonzero and must vanish on the prescribed residue divisors with their full multiplicities. Indeed all roots in a geometric point disk impose their multiplicity on the reduced restriction to the smooth curve, by factoring the local Weierstrass polynomial or by the integral disk bound. Thus full rank at either prime rules out that pattern.

At two expand each monomial over the field of a residue place to its specified multiplicity. In a unit chart take $x=x_0+T$ and compute the unique branch $y=(1+x^{29})^{1/29}$ with prescribed constant. The group of units of the truncated residue ring has exponent dividing $(2^f-1)2^{\lceil\log_2 m'\rceil}$ for a place of degree $f$ and multiplicity $m'$. The exponent is prime to 29 in the degrees used. Coefficients in a binary field basis give the rational evaluation matrix. At 59 use the [standard cusp and quadratic jets](../conic-exclusion/standard-contact.md#the-first-plane-equation-in-degree-nineteen) with the three individual cusp multiplicities.

| Degree | Binary disks after the character test in the transposition census | Allow a conic | Allow a cubic | Allow a quartic |
|---:|---:|---:|---:|---:|
| 16 | 24 | 3 | 3 | 24 |
| 18 | 127 | 9 | 21 | 82 |

All entries describe necessary conditions. In the first row the three disks allowing a cubic give exactly the pure-cusp pattern above at all three primes. The nine conic disks in the second row give the three displayed patterns up to permutation, again matching the actual ordered binary divisor. The fourteen additional full permutation-pullback disks in degree eighteen have $a=2m$ at the exponent prime by symmetry. The degree-two matrix at 59 has full rank for each of their four possible patterns. These disks therefore supply no extra conic case. [Census and character test](../cyclotomic-reduction/cusp-character.md#exponent-29-and-reduction-at-two)

For the upper bounds on the least degree, the coordinate transposition preserves the orbit and acts nontrivially on its field. In degree sixteen its fixed field is octic. Take the fixed coordinate as denominator. The nine symmetric homogeneous quartics $Z^{4-i-2j}(X+Y)^i(XY)^j$ with $i+2j\le4$ have affine values in that octic field, giving a rational quartic relation. In degree eighteen the 21 unrestricted quintic monomials give a rational quintic relation. This proves the two exact degree assertions.

## A denominator forced by the three cusp reductions

Write $u=XY/(X+Y)^2$ with $Z$ the fixed coordinate. Its degree is eight or nine respectively. Let $a_n>0$ be the leading coefficient of its primitive integral minimal polynomial. In the two incidence statements above, $a_n>10^{79}$ for a degree-16 point on a conic or cubic and $a_n>10^{76}$ for a degree-18 point on a conic.

In each case $u$ has a pole over every one of $2,29,59$, since some conjugate specializes to $C_k$. In the quotient field $L_{29}(u)$ is a 29th power, with $L_0=2,L_1=1,L_n=L_{n-1}-uL_{n-2}$. This degree-14 polynomial has leading coefficient $29$ and constant one, with all its other coefficients divisible by 29. At a pole over $2$ or $59$ the positive integral pole order is therefore divisible by 29. At 29 write $e$ for the ramification index and $s$ for the pole order. Since $e\le9<14s$, the valuation of $L_{29}(u)$ is $e-14s$, giving $s\equiv-2e\pmod{29}$. Thus $s\ge13$ in degree eight and $s\ge11$ in degree nine. The local Gauss norm of the primitive polynomial gives $v_q(a_n)=\sum_{P\mid q}f_P\max(0,-v_P(u))$. Consequently $118^{29}29^{13}\mid a_8$ and $118^{29}29^{11}\mid a_9$ in the respective cases. [Power equation and field recovery](closed-disks.md#an-equivalent-octic-equation)

[Reproduce both full censuses and plane ranks](plane_equations.py) from the parent notes directory with python-flint.

    python twentynine/plane_equations.py
