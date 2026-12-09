# A limit on local tests for quadratic Fermat points

A quadratic point on a Fermat curve and its conjugate span a rational line. This makes local factor tests on the family of rational lines a natural way to search for an obstruction. The following construction shows exactly what a fixed finite list of places can miss.

**Proposition.** Fix a prime $p\ge11$, a finite set $S$ of places of $\mathbb Q$, and $K=\mathbb Q(\sqrt{-3})$. There are infinitely many rational lines $L$ satisfying both properties below.

- At every $v\in S$, the intersection $L\cap F_p$ contains a reduced degree-two divisor whose coordinate algebra is $K\otimes\mathbb Q_v$.
- Over $\mathbb Q$ the entire intersection is a single closed point of degree $p$. It is already irreducible over a chosen $\mathbb Q_\ell$ for any prime $\ell\notin S$ with $\ell\ne p$.

At the prescribed places the degree-two divisors can be arbitrarily close to the two standard quadratic points on the distinguished line. The prime $\ell$ may be chosen after $S$. Thus an additional prime depending on the rational line can detect the obstruction.

## Construction

Use the chart $X=1,Z=T$ and the rational line $aX+Y+cZ=0$. Its section polynomial is
$$
 f_{a,c}(T)=1+T^p-(a+cT)^p.
$$
Let $\omega$ be a primitive cube root of unity. At $a=c=1$ the roots $\omega,\omega^2$ give the two standard points. For $p\equiv5\bmod6$, the derivative at $\omega$ equals $p(\omega-\omega^2)$ and is nonzero. At each $v\in S$, all sufficiently close $(a,c)$ retain a simple root near $\omega$ and its conjugate near $\omega^2$, by the local implicit function theorem. In a split algebra use the two disjoint disks in $\mathbb Q_v$. In a quadratic field use the two conjugate disks in $K_v$ small enough to exclude $\mathbb Q_v$. The same argument over $\mathbb C$ works at the real place.

For $p\equiv1\bmod6$ the standard line is tangent. Put $c=1$, $a=1-(p-1)s^2/2$, and substitute $T=\omega+sU$. At $(T,a)=(\omega,1)$ the derivatives are $f_T=0$, $f_a=-p$, $f_{TT}=-p(p-1)$. Consequently the substituted polynomial is divisible by $s^2$ and after division its specialization at $s=0$ is
$$
 \frac{p(p-1)}2(1-U^2).
$$
The branch at $U=1$ is simple. At each prescribed place choose $s$ nonzero and sufficiently small, obtaining a simple intersection near $\omega$, and the conjugate one near $\omega^2$. These remain simple under a small independent perturbation of $a,c$. This supplies a nonempty open set of permissible pairs at each $v$, including when $K_v/\mathbb Q_v$ is ramified.

At $\ell$ prescribe $a\equiv 1+\ell\bmod\ell^2$ and $c\equiv0\bmod\ell$. The constant coefficient $1-a^p$ has valuation one since $\ell\ne p$. Every intermediate coefficient is divisible by $\ell$, and the leading coefficient $1-c^p$ is a unit. This forces degree $p$ and Eisenstein irreducibility over $\mathbb Q_\ell$. There is no intersection at $X=0$, by that same leading coefficient. Weak approximation in the two rational parameters meets this open condition and every prescribed local open set simultaneously. There are infinitely many such pairs, for example by imposing distinct open conditions at a further place. [Weak approximation](https://math.mit.edu/~poonen/papers/Qpoints.pdf)

## One line works for many exponents at once

Let $B\ge2$ be an integer, choose a prime $B<\ell\le2B$, and put $M=\prod_{q\le B}q^3$ over primes $q$. Use the Chinese remainder theorem to take positive $a,c\le M\ell^2+1$ with
$$
 a\equiv c\equiv1\bmod M,\qquad a\equiv1+\ell\bmod\ell^2,\quad c\equiv0\bmod\ell .
$$
This **same line** passes all the local degree-two tests at $q\le B$ for every prime $p\ge11$ with $p\equiv5\bmod6$ and $p\ne\ell$, and fails the test at $\ell$ for every such $p$.

Indeed at $\omega$ the perturbed value lies in $q^3\mathcal O_{K_v}$ and the derivative is congruent to $p(\omega-\omega^2)$ modulo $q^3$. With $v(q)=1$, this derivative has valuation at most one, including $q=p$ and the ramified prime three. Hensel's strict inequality yields a root at distance of valuation at least two from the center. The conjugate root lies in a disjoint disk even at three. The Eisenstein argument at $\ell$ is unchanged. In particular, taking $B=\ell-1$ prescribes the **exact first obstructing prime** $\ell$ on a single line for all these exponents. If $H=\max(1,a,c)$, then $\log H\le 3\sum_{q\le B}\log q+2\log(2B)+O(1)=O(B)$. Thus along such examples the least finite prime detecting failure is at least a constant times $\log H$. For fixed $p\equiv5\bmod6$ the heights are unbounded since each of these lines has a finite obstructing prime.

At $p=29$ the line with $a=58{,}925{,}043{,}451$ and $c=3{,}367{,}145{,}341$ passes at $2,3,5,13,29,59$ and its section is Eisenstein at seven. These places include inert, split and ramified behavior for the proposed quadratic field. At $p=31$ the verifier exercises the tangent case, including the place 31. It evaluates $f/f'^2$ in $\mathbb Q(\omega)$ and verifies divisibility by $q$ in both integral-basis coordinates at each test prime. The approximating centers in the two conjugate disks differ by $\omega-\omega^2$ and the Hensel corrections are divisible by $q$. The verifier also checks every coefficient in the Eisenstein test.

~~~sh
python check_local_lines.py
~~~

The implication for a search is specific. To exclude quadratic points on the whole curve one needs some constraint coupling the local data across places, a bound that makes the rational parameters exhaustible, or a proof that selects a successful auxiliary prime for each possible line. Knowing the right quadratic algebra at arbitrarily many preassigned places still permits all the examples above. [Exact arithmetic certificate](check_local_lines.py)

## Lines through a rational cusp at the exponent prime

Let $p$ be prime and consider $b(Y-Z)=aX$ for nonzero integers $a,b$. If $p\nmid a(a+b)$, the residual intersection after removing the cusp $[0:1:1]$ is one closed point of degree $p-1$. The coefficients may vary with $p$. In particular, on each fixed such line with $a+b\ne0$, only prime divisors of $a(a+b)$ escape this test. The statement is unconditional. [Lean proof](CuspPencil.lean)

In the affine chart $Z=1$ put $T=Y-1$ and substitute $X=bT/a$. After removing the factor $T$, the remaining polynomial is
$$
 a^p\frac{(1+T)^p-1}{T}+b^pT^{p-1}.
$$
Its leading coefficient $a^p+b^p$ is congruent to $a+b$ modulo $p$, so the intersection has its full affine degree. Its constant coefficient is $pa^p$, and each intermediate coefficient is divisible by $p$. Eisenstein's criterion applies to the primitive part. The polynomial identity also proves the field-degree lower bound directly for every containing number field. For example, the line $Y=Z+X$ has a single residual orbit of degree $28$ at exponent $29$.

From `notes/uniform-fermat/lean`, run

```sh
lake build Mathlib.RingTheory.Polynomial.Eisenstein.Basic Mathlib.RingTheory.Polynomial.GaussLemma Mathlib.NumberTheory.NumberField.Basic Mathlib.FieldTheory.Minpoly.Finite Mathlib.FieldTheory.Finite.Basic Mathlib.Data.Nat.Choose.Dvd Mathlib.Tactic
lake env lean ../../fermat-minimum-degree/line-irreducibility/CuspPencil.lean
```
