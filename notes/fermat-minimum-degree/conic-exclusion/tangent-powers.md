# Powers of a Fermat cusp tangent

Let $p$ be prime, $t=y-1$ and $x^p+y^p=1$. A deformation of the tangent $t=0$ can force the degree of every intersection point even when the coefficients of the auxiliary curve vary with $p$. The results here are unconditional.

## A degree constraint at several primes

Fix positive integers $h,M$ and $0\le r\le h$ with $r<p$. Consider
$$
 A t^h=M\{x^r E(x,t)+tJ(x,t)\},
$$
with integral coefficients, $\deg E\le h-r$ and $\deg J\le h-1$. Take any finite set $T$ of prime divisors of $M$ at which $A$ and $E(0,0)$ are units. Write $k_q=v_q(M)$, $s_q=1$ if $q=p$ and $0$ otherwise. If $p\in T$, assume
$$
 h<k_p(p-1),\qquad rh<k_p(p-r).
$$
For a conic these inequalities always hold at $p\ge11$. Set $N=hp-r$ and $g=\gcd_{q\in T}(k_q+s_qh)$. Every intersection point with $x\ne0$, and every intersection point if $r=0$, satisfies
$$
                       N\mid g[\mathbb Q(x,y):\mathbb Q].
$$
The same divisibility holds for every number field containing the point. Thus a set of coefficient primes with $\gcd(N,g)=1$ forces full residual degree. [Lean proof of the degree constraint](CuspTangentPower.lean)

Here is the local calculation. Normalize the additive valuation $v$ of a prime over $q$ by $v(K^\times)=\mathbb Z$ and write $e=v(q)$. The Fermat equation gives $v(x)\ge\min(0,v(t))$. If $v(t)\le0$, the right side of the auxiliary equation has valuation at least $k_q e+h v(t)>h v(t)$, a contradiction. Thus $v(t)>0$, reduction gives $v(x)>0$, and $hv(t)\ge k_qe$. For $x\ne0$, $t$ is nonzero. The strict inequality $(p-1)v(t)>s_qe$ makes $pt$ the unique lowest term in $(1+t)^p-1$. Hence $pv(x)=s_qe+v(t)$. At $r=0$ a putative point with $x=0$ would force $t=0$ by the same binomial calculation and then contradict the unit constant term. The second slope inequality gives $(p-r)v(t)>rs_qe$, so $v(t)>r v(x)$. Now $E$ is a unit and $tJ$ has valuation strictly above that of $x^r E$. Substitution gives
$$
              (hp-r)v(x)=(k_q+s_qh)e .
$$
Multiply by the residue degree and sum over the primes above $q$. This gives $N\mid(k_q+s_qh)[K:\mathbb Q]$ for every $q\in T$. Taking their gcd gives the stated result.

For $T\ne\varnothing$, the projective section has no points at infinity. Any such point would specialize at $q\in T$ to $Y=Z=0$, which also forces $X=0$ on the Fermat curve. At the rational cusp $x=t=0$ the order of $t$ in the characteristic-zero local parameter $x$ is $p$. Thus the intersection multiplicity there is exactly $r$, including zero when $r=0$. The same valuation calculation excludes other points with $x=0$ since the Fermat equation then forces $t=0$. Bézout gives residual degree $N$. Consequently $\gcd(N,g)=1$ gives a single simple residual orbit. This geometric deduction uses Bézout in addition to the Lean divisibility theorem.

In particular, suppose $r=0$, $1\le h<p-1$ and $\gcd(M,A E(0,0))=1$. A point of degree below $p$ would force every $k_q+s_qh$ to be a multiple of $p$. Thus $M$ must be a perfect $p$th power if $p\nmid M$. If $p\mid M$, then $p^h M$ must be a perfect $p$th power. For a double tangent at $p=29$ with unit cusp digit, this already excludes every depth $k_p$ outside $27\bmod 29$.

## An irreducibility theorem and an example at 29

For $A t^h=M(Bx+C)$ with $AB\ne0$ and $h\ge2$, elimination gives
$$
 (AT^h-MC)^p+(MB)^p((1+T)^p-1).
$$
Its degree is $hp$. It is irreducible over $\mathbb Q$ whenever the good coefficient primes have adjusted multiplicities with gcd coprime to $hp$. Indeed every irreducible factor gives an actual point over its root field by $y=1+T$ and $x=(AT^h-MC)/(MB)$. Applying the degree constraint forces that factor to exhaust the polynomial. [Lean statement and proof](TangentSection.lean)

At $p=29$, take $t^2=5^2 11^{29}(1+x)$. The adjusted multiplicities are $2$ and $29$. Above 5 every field degree is a multiple of 29, and above 11 every field degree is even. Together they force degree 58. Exact rational factorization and local factorization give the following degrees.

| Field | Factor degrees |
|---|---|
| $\mathbb Q$ | 58 |
| $\mathbb Q_5$ | 29, 29 |
| $\mathbb Q_{11}$ | 2, 56 |

Other examples show how much a single-prime test can lose. In the following conics put $M=q^k$. The cases $r=0,1,2$ use respectively $t^2=M(1+x)$, $t^2=Mx$ and $t^2=M(x^2+t)$. For $r=2$, $x^2=t(t-M)/M$ and $x^{29}=1-(1+t)^{29}$ recover $x$ rationally away from the cusp.

| $q$ | $k$ | $r$ | Residual degrees over $\mathbb Q$ | Degrees over $\mathbb Q_q$ |
|---:|---:|---:|---|---|
| 29 | 1 | 0 | 58 | 58 |
| 29 | 2 | 0 | 58 | 29, 29 |
| 29 | 1 | 1 | 57 | 19, 38 |
| 29 | 1 | 2 | 56 | 56 |
| 2 | 1 | 1 | 57 | 57 |

These certificates cover the indicated tangent deformations. For instance, a conic whose perturbation along the tangent has lower nonzero coefficients divisible by $q$ may require several slopes. The low-degree points on arbitrary auxiliary curves remain to be classified. [PARI/GP certificate](check_tangent_contacts.gp) · [Build commands](contact-discriminant.md#reproduction)
