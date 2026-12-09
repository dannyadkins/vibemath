# Tangencies on rational quadratic graphs at every prime exponent

Let $p\ge11$ be prime, $G(X)=aX^2+bX+c\in\mathbb Q[X]$ with $a\ne0$, and $F=X^p+G^p-1$. A repeated root is a point at which this graph is tangent to the affine Fermat curve. Its field is $\mathbb Q(x)$, since $y=G(x)$.

**Unconditional computer-assisted theorem, proof draft.** If $a=1$ or $a=-1$, every root of $F$ is simple except that $x=0$ has multiplicity exactly two when $b=0,c=1$. This holds for all rational $b,c$ with unrestricted denominators, for every prime $p\ge11$. For arbitrary $a\in\mathbb Q^\times$ and every prime $p\ge29$, there are at most two distinct geometric tangencies. In particular a repeated irreducible factor then has degree at most two. These statements concern multiplicities. A simple factor can still give a point below the proposed minimum.

## Height of the coefficients from two or three points

Use the absolute logarithmic projective height $h$. At a repeated root let $y=G(x)$, $n=p-1$, and $\eta=h([1:x:y])$. The two equations $x^p+y^p=1$ and $U(x)=x^n+y^n(2ax+b)=0$ give
$$
                       y^n(c-a x^2)=1.                                  \tag{1}
$$
In particular $y\ne0$. The local triangle inequalities in the Fermat equation give $\eta\le h(y)+(\log2)/p$, including at nonarchimedean places with zero additive error.

First take $a=\pm1$ and a nonrational repeated root. Let $z\ne x$ be a conjugate and $v=G(z)$. The pairs $(x,y),(z,v)$ have the same $\eta$. Direct interpolation gives
$$
\begin{aligned}
 b(x-z)&=y-v-a(x^2-z^2),\\
 c(x-z)&=xv-zy+a xz(x-z),\\
 (c-a x^2)(x-z)&=xv-zy-a x(x-z)^2 .
\end{aligned}
$$
For a ratio of two integer polynomials in these two pairs, with respective degrees at most $i,j$ in the pairs, its height is at most $(i+j)\eta+\log L$, where $L$ is the larger coefficient $\ell^1$ norm. This follows place by place after homogenizing numerator and denominator to bidegree $(i,j)$. In the first two identities take $(2,2)$ and $L=4$, and in the third $(3,2)$ and $L=6$. Hence $n h(y)\le5\eta+\log6$. For $H(r)=\max(|u|,v)$ in the reduced expression $r=u/v$ with $v>0$, we get
$$
     (p-6)\eta\le\log12,qquad
     \max(H(b),H(c))\le 4\cdot12^{4/(p-6)}.                            \tag{2}
$$

For arbitrary $a$ write $(a,b,c)=(A,B,C)/D$ with $D>0$ and primitive integer quadruple. Let $H=\max(|A|,|B|,|C|,D)$. Suppose there are three distinct geometric tangencies; let $\eta_*$ be the largest of their three heights. The rows $(x_i^2,x_i,1,y_i)$ give the coefficient vector by signed maximal minors. The Vandermonde on the three distinct $x_i$ is nonzero, and each determinant has at most six terms, of degree at most two in each pair. Thus $\log H\le6\eta_*+\log6$. By (1), $n h(y_i)=h((C-Ax_i^2)/D)\le\log H+2\eta_i+\log2$. It follows that
$$
                  (p-9)\eta_*\le\log24,qquad H\le6\cdot24^{6/(p-9)}.    \tag{3}
$$
For $p\ge29$ this gives $H<p$. In particular all coefficients are integral at $p$, and $a$ is a unit there.

## What a tangency can reduce to at the exponent prime

Assume that $a$ is a unit and $b,c$ are integral at $p$. All roots of $F$ are integral there because its leading coefficient is a unit. For a common monic rational factor of $F,U$, its monic reduction divides both reductions with its degree preserved. In fact the same divisibility holds for the product of any Galois-stable collection of distinct common roots. Write the reduced coefficients as $a,b,c$. The reduction of $F$ is the $p$th power of $s=aX^2+(b+1)X+c-1$.

A common root $z$ has $G(z)=1-z$. If $z$ is quadratic over $\mathbb F_p$, write $z'=z^p\ne z$, the other root of $s$. Then $2az+b=a(z-z')-1$. Multiplying the equation $U(z)=0$ by $z(1-z)$ gives
$$
 z'(1-z)+z(1-z')\big(a(z-z')-1\big)
       =(z-z')\big(az-azz'-1\big)=0 .
$$
Thus $az=1+azz'$ is fixed by Frobenius, a contradiction. At a rational $z\ne0,1$, Fermat's little theorem gives $U(z)=1+2az+b$. This forces $z$ to be the double root of $s$, so it is the unique common residue in this case. The residue $1$ never works. The residue $0$ works only when $c=1,b=0$, in which case $s$ is simple at zero, its other root cannot work, and $U'(0)=2a\ne0$.

At a rational double root $z\ne0,1$, the additional condition $U'(z)=0$ is $2az(1-z)=1$, by differentiating $U$ and using $G'(z)=-1$. Substitution of $2az=-b-1$ gives two necessary congruences for a common rational factor of degree at least two:
$$
          (b+1)^2-4a(c-1)=0,qquad
          (b+a+1)^2+2a-a^2=0\pmod p.                                 \tag{4}
$$

There is a further restriction for degree at least three. Modulo $(X-z)^p$ the polynomial $XG(X)U(X)$ equals
$$
 zG(X)+X(1-z)G'(X)=a(2-z)X^2+bX+zc .
$$
This follows by Frobenius on $X^p$ and $G(X)^p$. Since $XG(X)$ is a unit in this disk, the multiplicity is at most two unless the displayed quadratic vanishes identically. The latter forces $z=2,b=c=0,4a=-1$ in the residue field. Under (3) at $p\ge29$ this forces $B=C=0$ as integers. But for $G=aX^2$, $F$ is the composition of $T+a^pT^2-1$ with $X^p$. Its roots are nonzero and simple since $1+4a^p\ne0$ for rational $a$ by the 2-adic valuation. This proves the three-point assertion.

## A finite proof covering all rational coefficients at leading coefficient ±1

For $p\ge53$, (2) gives $H(b),H(c)\le4$ since $5^{47}>4^{47}12^4$. Write $b=u/v$ in lowest terms. For $p\ge163$ the coefficients are integral at $p$. With $a=1$, the numerator in the second congruence of (4), written over $v^2$, is $(u+2v)^2+v^2$, positive and at most 160. With $a=-1$ it is $u^2-3v^2$, a nonzero integer of absolute value at most 48. Neither can vanish modulo $p$.

For the primes from 11 through 157, the [certificate](graph_tangencies.py) enumerates every reduced rational coefficient of height satisfying (2), using integer powers for the bound. When a denominator is a multiple of $p$, the pair survives the first test automatically. The other pairs must satisfy (4). This leaves 189,493 exponent/coefficient triples for leading coefficient $1$ and 206,166 for $-1$. For each triple the program finds an auxiliary prime $q$ avoiding both denominators for which $\deg\gcd(F,U)\bmod q<2$. Since the leading coefficient is a unit at $q$, a nonrational common factor is impossible. The tables are cached by residue class. As a separate check the program verifies both multiplicity restrictions for every quadratic with unit leading coefficient over $\mathbb F_{11},\mathbb F_{13},\mathbb F_{17}$.

The remaining rational points on the affine Fermat curve are $(0,1),(1,0)$ by [Fermat's Last Theorem](https://annals.math.princeton.edu/1995/141-3). At $(1,0)$ the derivative of $F$ is $p$. At $(0,1)$ the derivative is $pb$, and when $b=0,c=1$ the quadratic coefficient is $pa\ne0$. This completes the stated classification. The graph has projective point at infinity $[0:1:0]$, which is off the Fermat curve.

The [Lean file](GraphTangencies.lean) verifies the chord identities, the tangent unit equation, the exclusion of the quadratic Frobenius orbit, the two congruences, and the polynomial congruence modulo the $p$th power of the local parameter. The height argument and the passage between number fields and reductions are manuscript arguments. Run `python graph_tangencies.py` with python-flint. In the pinned environment in `../thirteen/lean`, run `lake env lean ../../conic-exclusion/GraphTangencies.lean`.
