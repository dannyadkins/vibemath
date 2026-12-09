# An irreducible Fermat section through two rational cusps

Let $p\ge5$ be prime, let $\lambda=u/v\ge0$ be in lowest terms with $v>0$, and assume $p\nmid v(u+v)$. On the Fermat curve $X^p+Y^p=Z^p$, the conic
$$
 X^2+Y^2+\lambda(X+Y-Z)^2=Z^2
$$
meets $(1:0:1)$ and $(0:1:1)$ with multiplicity two each. **The entire remaining intersection is a single closed point of degree $2p-4$ over $\mathbb Q$.** This holds unconditionally. In particular the unit circle has this property at every prime $p\ge5$. The parameters may vary with $p$. Lean proves irreducibility of the residual polynomial and the field-degree inequality for the original Fermat coordinates. [Formal proof](TwoCuspConic.lean)

There is a larger range with an explicit threshold. Allow any rational $\lambda=u/v$ in lowest terms with $v>0$ and $p\nmid v(u+v)$. The only possible residual closed-point degrees are $p-2$ and $2p-4$. If
$$
                 (1+\lambda)p(p-1)>16,
$$
there is exactly one residual orbit of degree $2p-4$. In particular this holds eventually for **each fixed rational $\lambda>-1$**. For the nonnegative parameters the threshold is automatic at $p\ge5$. The field-degree alternatives, the threshold, and the degree lower bound over a number field are all checked by Lean.

## Why an even-degree polynomial must be irreducible

Put $d=2v$, $e=u+v$ and take the coordinate $t=(x+y-1)/(1-x)$. The conic is parametrized by
$$
 A=e t^2+d t,\qquad B=d(1+t),\qquad Q=B+e t^2,qquad (X:Y:Z)=(A:B:Q).
$$
These quadratics have no common projective zero. At every finite parameter $Q-A=d$ and the parameter is recovered as $(A+B-Q)/(Q-A)$. At infinity the image is $(1:0:1)$. The parameter zero gives $(0:1:1)$. Thus the field of any finite point is the field of its parameter, including when the image is at infinity in the original plane.

Write $H=A^p+B^p-Q^p$ and $R=H/t^2$. At zero use $Q-B=e t^2$ and at infinity use $Q-A=d$. The difference-of-powers identity gives
$$
 \deg R=2(p-2),\qquad R(0)=-epd^{p-1},\qquad \operatorname{lc}R=-dpe^{p-1}.
$$
Reduction modulo $p$ gives $\bar R=d t^{p-2}$, since $A+B-Q=dt$. Both end coefficients have valuation exactly one. If $R=g h$ with two integral factors of positive degree, both reductions are nonzero monomials. At least one factor has nonzero constant term modulo $p$, so that factor reduces to a constant. Its leading coefficient must then vanish modulo $p$. The other leading coefficient survives, since the leading coefficient of $R$ has valuation one. That factor therefore has degree $p-2$ over $\mathbb Q$, and so does its complement. Gauss's lemma handles rational factorizations and integer content.

Each putative factor has odd degree. For real $t$, $Q>0$ and
$$
 Q^2-A^2-B^2=d(2e-d)t^2\ge0 .
$$
Hence $x=A/Q$ and $y=B/Q$ lie in the closed unit disk. A real solution of $x^p+y^p=1$ in that disk has to be $(1,0)$ or $(0,1)$, because $x^p\le |x|^2$ and $y^p\le |y|^2$, with equality in the sum only at these two points. Both double cusps were removed. The residual polynomial has no real root, so the proposed odd-degree factors cannot exist. This proves the assertion.

The residual point is non-torsion. A coordinate cusp has degree one or $p-1$. At a torus torsion point the two $p$th powers are conjugate primitive sixth roots, so each affine coordinate has order $6$ or $6p$. The generated cyclotomic field then has degree two or $2(p-1)$. Each of these degrees differs from $2(p-2)$ for $p\ge5$.

At $p=29$, both $\lambda=0$ and $\lambda=3/7$ give one rational orbit of degree 54. PARI factors each residual polynomial over $\mathbb Q_{29}$ as two factors of degree 27. The certificate also checks the residual shapes for 111 eligible choices with $5\le p\le97$. [Exact computations](check_conic_pencils.gp)

## The threshold near the degenerate parameter

Put $h=e/d=(1+\lambda)/2$. Suppose $h>0$ and a residual point is real. At its finite parameter $t\ne0$ we have $A=Q-d<Q$ and $B=Q-e t^2<Q$. The equation $A^p+B^p=Q^p$ and oddness of $p$ imply $Q>0$. Thus $x,y<1$, and the Fermat equation forces $x,y>0$. Interchange them so $y\le x$. Write $s=x+y-1$ and $u_0=1-x$. Direct substitution in the conic gives
$$
       (1-x)(1-y)=h s^2,\qquad s=dt/Q\ne0.
$$
Since $x^p\ge1/2$, the geometric series for $1-x^p$ gives $p u_0\le2y^p$. In particular $u_0\le 2y/p\le y/2$ and $s=y-u_0\ge y/2$. The geometric series for $1-y^{p-1}$ gives $(p-1)(1-y)y^{p-2}\le1$. Consequently
$$
 p(p-1)(1-x)(1-y)\le 2 y^2 (p-1)(1-y)y^{p-2}\le2y^2\le8s^2 .
$$
A residual real point therefore requires $p(p-1)h\le8$. This proves the threshold, since a proper rational factor has odd degree. The degree alternatives themselves only use reduction modulo $p$ and hold for either sign of $h$. At $p=29$ the parameter $-49/50$ satisfies the strict inequality. At $-9999/10000$ a Sturm count gives two real residual roots, while exact rational factorization still gives one degree-54 orbit. This is a limit on the real-root argument. Primes dividing $v(u+v)$ and conics outside this pencil require other methods.

## Other diagonal conics

For $a x^2+b y^2=c$, use $t=x/y$, $S=1+t^p$, and $R=a t^2+b$. For odd $p=2m+1$ and $cRS\ne0$, the exact equation for the ratio is $c^p S^2-R^p=0$. Recover $y=R^m/(c^m S)$ and $x=ty$ in the same field. For this eliminant $F$ one has
$$
 R F'-p R'F=2pc^p t S(b t^{p-2}-a).
$$
For $x^2+r y^2=1$, at a nonzero critical ratio with $r t^{p-2}=1$, put $z=r/t^2$. Then $z^{p-2}=r^p$ and $r^2(t^2+r)^{p-2}=(1+z)^{p-2}$. This reduces the nontrivial critical ratios to one binomial family even for a moving coefficient. The general irreducibility and discriminant estimates for those ratios remain open here. [Lean identities and field-preserving reconstruction](DiagonalConicSection.lean)

## Verification

From the pinned Lean project in `notes/uniform-fermat/lean`, run

```sh
d=../../fermat-minimum-degree/conic-exclusion
lake build Mathlib.FieldTheory.IsRealClosed.Real Mathlib.FieldTheory.Finite.Basic Mathlib.RingTheory.Polynomial.GaussLemma Mathlib.NumberTheory.NumberField.Basic Mathlib.FieldTheory.Minpoly.Finite Mathlib.Tactic
lake env lean "$d/TwoCuspConic.lean"
lake env lean "$d/DiagonalConicSection.lean"
gp -fq -s 100M "$d/check_conic_pencils.gp"
```
