# Reading cusp multiplicity differences at a second prime

Let $p\ge11$ be a regular prime. Let $D$ be a rational effective divisor of torus points on $X^p+Y^p+Z^p=0$, of degree $d\le p-2$. Let $c_X,c_Y,c_Z$ count its geometric specializations to the corresponding coordinate cusps in characteristic $p$. Use the primitive homogeneous norm of $X+TY$ to define $Q_{XY}(T)$, up to sign. Write $\zeta$ for a primitive $p$th root. Then
$$
 \frac{Q_{XY}(\zeta)}{Q_{XY}(\zeta^{-1})}
      \in \zeta^{\,d+c_X-c_Y}\,\mathbb Q(\zeta)^{\times p}.                 \tag{1}
$$
The same formula holds for the other ordered pairs. This manuscript deduction uses regularity of $p$ and the [permutation symmetry of the noncuspidal reduction](exponent-orbits.md). The noncuspidal points may belong to any of its permutation orbits. The class number of $\mathbb Q(2^{1/p})$ and uniform height inequalities play no role.

## Recovering the root of unity

The [cyclotomic norm argument](README.md#a-norm-in-the-fixed-cyclotomic-field) gives the quotient as $\zeta^k\gamma^p$ for some $k$, with $\gamma$ a unit at $p$. Work to first order in $\lambda=\zeta-1$, with $v(p)=1$. For any embedding specializing to $C_Z$ write $X/Y=-1+u$ and $z=Z/Y$. Its ramification index $e$ satisfies $e\le d\le p-2$. The term $pu$ has strictly least valuation in $(-1+u)^p+1$, since $v(u)\ge1/e>1/(p-1)$. Hence
$$
 v(u)=pv(z)-1\ge p/(p-2)-1>2/(p-1).
$$
In the local ratio $(\zeta-1+u)/(\zeta^{-1}-1+u)$ this permits replacing the ratio by $-\zeta$ with relative error of valuation strictly greater than $1/(p-1)$. The full cusp product is in $\mathbb Q_p(\zeta)$ by local Galois invariance. Its relative error thus lies in $(\lambda^2)$. This argument also covers a cusp cluster of multiplicity greater than $(p-1)/2$.

The other factors form a primitive local polynomial whose reduction is proportional to $T^{c_X}R(T)$, where $R$ has precisely the noncuspidal signed ratios as roots and $R(0)R(1)\ne0$. Here $\deg R=n=d-c_X-c_Y-c_Z$. The specialization theorem makes the roots of $R$ invariant under inversion with multiplicities. Thus $R(T)=T^nR(T^{-1})$ in characteristic $p$, with scalar one by evaluation at $T=1$. As $p\in(\lambda^2)$ and the noncusp factors give units at $\zeta^{\pm1}$, their ratio is $\zeta^{2c_X+n}$ modulo $\lambda^2$. The total ratio is $(-1)^{c_Z}\zeta^{c_Z+2c_X+n}$ to this precision. Its reduction modulo $\lambda$ forces $\gamma\equiv(-1)^{c_Z}$ there. Raising a principal unit to the $p$th power makes it one modulo $\lambda^2$. Since $\zeta^k\equiv1+k\lambda\pmod{\lambda^2}$, this determines $k\equiv d+c_X-c_Y\pmod p$ and proves (1).

## A test using only the second reduction

For any prime $\ell\ne p$ let $f=\operatorname{ord}_p(\ell)$, $s=(\ell^f-1)/p$ and let $\xi$ have order $p$ in $\mathbb F_{\ell^f}$. Whenever both evaluations are units, reduction of (1) gives
$$
  \left(\frac{\bar Q_{XY}(\xi)}{\bar Q_{XY}(\xi^{-1})}\right)^s
       =(\xi^s)^{d+c_X-c_Y}.
$$
This also yields a symmetry criterion for **every** residue degree $f$. If $p\nmid s$ and the reduction of $D$ at $\ell$ is preserved by exchanging $X,Y$, then $c_X=c_Y$ at $p$. In fact the homogeneous norm form of degree $d$ is reciprocal up to a scalar whose square is one, because the swap has order two. At least one nonidentity $p$th root is a unit evaluation since $d<p-1$, and reciprocity makes the inverse evaluation a unit too. Their ratio is $\pm\xi^d$. The sign dies under the $s$th power, since $s$ is even in odd residue characteristic. Now $\xi^s$ has exact order $p$ and $|c_X-c_Y|<p$. In particular, full permutation symmetry of the reduction at one such prime forces equal cusp counts at the exponent prime.

If $f$ is even and $\bar Q_{XY}(\xi)\ne0$, formula (1) gives
$$
    \big(\bar Q_{XY}(\xi)^s\big)^2=(\xi^s)^{d+c_X-c_Y}.                      \tag{2}
$$
Indeed $\ell^{f/2}$-Frobenius sends $\xi$ to $\xi^{-1}$ and inverts every value of the $s$th-power character. The conjugate evaluation is also a unit, so the reduced $p$th power in (1) dies on raising to $s$. This proves (2), including when $p\mid s$. In that case the left character value is always one because its order divides the odd prime $p$. When $p\nmid s$ define $\chi(q)$ by $q^s=(\xi^s)^{\chi(q)}$. Changing the primitive polynomial by a prime-field unit has no effect, since $p\nmid\ell-1$ and $s$ is a multiple of $\ell-1$.

Whenever all three evaluations are units the cusp counts cancel in their cyclic product. In particular
$$
 2\big(\chi(\bar Q_{XY}(\xi))+\chi(\bar Q_{YZ}(\xi))+\chi(\bar Q_{ZX}(\xi))\big)
       \equiv 3d\pmod p.
$$
All three evaluations are automatically units when $d<f$, by the degree of $\xi$ over $\mathbb F_\ell$ and primitivity. Each character in (2) can be computed by multiplying the linear factors over the geometric points of the reduction with their multiplicities. The equality up to a residue scalar follows from the Gauss norm. Thus a single good-prime reduction determines the three cyclic cusp differences modulo $p$, without a prescribed reduction at $p$. [Lean proof of the character identity from the Kummer relation, and polynomial reciprocity for standard support](../twentynine/InertCharacter.lean)

## Exponent 29 and reduction at two

Here $f=28$ and $29\nmid s$. Represent the residue field by $\mathbb F_2[T]/\Phi_{29}$. For example the characters of $T,T+1,T^2+T+1$ at $\xi=T$ are $1,15,1$. In degree three neither binary place of degree three satisfies the cyclic-product condition. This rules out both reductions for any rational torus divisor of that degree, independently of the pure-field class-number hypothesis.

For degree sixteen now assume that $\mathbb Q(2^{1/29})$ has odd class number. The [ordered specialization](../twentynine/ordered-specialization.md) and the [transposition calculation](../twentynine/closed-disks.md) show that the reduction at 29 and 59 is
$$
 a(C_i+C_j)+2mC_k+bW,\qquad a+b+m=8,
$$
where $k$ is fixed by the coordinate transposition and $W$ is the standard quadratic pair. A required transposition restricts to a full fiber divisor at two, with multiplicities at the branch locus. For each of the 27 remaining binary disks, test (2) in all coordinate pairs for each possible $k,a,b,m$. This excludes three disks entirely and leaves at most three patterns per disk. Among six initial disks consisting of one place of degree sixteen, three survive. For any of these three the triple $(a,b,m)$ must be $(1,4,3)$ or $(3,1,4)$.

| Admissible ordered patterns | Number of degree-16 binary disks |
|---:|---:|
| 0 | 3 |
| 1 | 3 |
| 2 | 6 |
| 3 | 15 |

In degree eighteen the previous sieve had 133 disks forcing a coordinate swap, alongside fourteen full permutation-pullback disks. The same test excludes six of the 133. Their reductions comprise one degree-16 place together with either a double rational cusp or the quadratic place. In the other 127 disks the numbers of ordered patterns per disk are one (33 disks), two (33), three (60) and twelve (one). The count of twelve retains the choice of the fixed coordinate. For a full permutation-pullback disk the symmetry criterion forces $a=2m$ at the exponent prime, so the only unordered triples $(a,b,m)$ are $(0,9,0),(2,6,1),(4,3,2),(6,0,3)$.

[Replay the degree-16 and degree-18 censuses and character tests](../twentynine/inert_character.py) with python-flint from the parent notes directory.

    python twentynine/inert_character.py
