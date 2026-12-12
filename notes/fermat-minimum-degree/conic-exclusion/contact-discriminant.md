# Critical reductions and the discriminants of Fermat point fields

A [local refinement](critical-clusters.md) counts coincident reductions and wild ramification. For monic integral sections it includes every place of critical value valuation one in the field discriminant bound.

Let $n=p-1$ and let $F=(X^p+(1-X)^p-1)/p$ for an odd prime $p$. For each distinct monic rational irreducible factor $g$ of $F$, take the point field $K_g=\mathbb Q[X]/(g)$ and write $D=\prod_g |\mathrm{Disc}(K_g)|$. This counts once per closed point, even when a factor occurs twice. Write
$$
H_n=\sum_{\xi^n=1}\log^+|1+\xi|,\qquad \log^+0=0.
$$

Assuming the supplied relative $abc$ proposition, for every $c<1$ and all sufficiently large primes,
$$
                          \log D\ \ge\ c n H_n .
$$
For every $0\le b<1/6$ some point field has root discriminant greater than $\exp(bn)$ for all sufficiently large primes. Here the exponent threshold may depend on $b$. To see the second assertion, use $6H_n\ge n$ and choose $6b<c<1$. If every field had log root discriminant at most $bn$, then $\log D\le bn\sum_g \deg g\le bn^2$, a contradiction. The roots $0,1$ and the primitive sixth roots generate only $\mathbb Q$ and $\mathbb Q(\sqrt{-3})$, so for fixed positive $b$ the witness eventually lies in the residual section. The inequality leaves open the number of residual factors. [Lean proof of the field-discriminant sum](../mirimanoff/LineFieldDiscriminant.lean) · [Prime-exponent theorem constructing the witness field](../mirimanoff/LargePointField.lean)

## Local arithmetic

Let $A$ be a commutative ring, $J$ the ideal of section equations, and $A\to\mathcal O_{K_i}$ a finite family of maps killing $J$. Take distinct maximal ideals $m$ of $A$ with finite residue fields, each containing the common kernel. For each center choose a rational prime $q$ and a positive integer $r$. A certificate consists of an element $u\notin m$ with $qu\in m^r+J$. Then
$$
                  \prod_m |A/m|^{r-1}\mid \prod_i |\mathrm{Disc}(K_i)|.
$$
A center contains the kernel of at least one map by primality and finiteness. Integrality lifts it to a prime $P$ of the corresponding maximal order. There $q\in P^r$, so $P^{r-1}$ divides the different. Distinct centers assigned to one field give distinct primes. The residue field at $P$ contains $A/m$. Multiplication and the norm of the different give the assertion. The criterion works when the coordinate order has index divisible by $q$. [Lean proof](ContactDiscriminant.lean)

For a monic polynomial over $\mathbb Z$ there is a test at a list of distinct geometric residue roots. Take a ring map $\psi:R\to k$ into a finite field of characteristic $q$, put $P=\ker\psi$, and choose lifts $a$ with distinct images. For every lift require $F(a)\in P\setminus P^2$ and $F'(a)\in P$. Then $q$ to the power of the number of chosen roots divides the product of the point-field discriminants. To prove this, group images by their minimal polynomial over $\mathbb F_q$. For each such polynomial $t$, its square divides the reduction of $F$. Lift the factorization to $F=T^2L+qU$. The first-order condition forces $U$ to survive at the center. Its residue degree accounts for all chosen roots with this minimal polynomial. The list need not be Frobenius-stable. Applying this test to the retained cyclotomic centers gives the unconditional bound $W_n\le\log D$ for the critical weight in the [line determinant proof](../mirimanoff/line-determinant.md). [Lean proof for finite residue fields](GeometricContact.lean)

For two plane equations, let $w$ be a lift of the residue coordinates of $x$ and choose coefficients $l,m$ so that $l\nabla F(w)+m\nabla G(w)$ vanishes in the residue field. If $lF(w)+mG(w)=qU\bmod (\ker\psi)^2$ and $U$ survives, divided differences give the preceding certificate for $r=2$. A simple residue parameter can be lifted modulo the square of the center by a single Newton step inside the original ring. To use this for the whole Fermat curve one still needs a uniform lower bound on the total weight of such centers as the auxiliary plane equation varies, including the cost of omitting primes where a chosen affine chart fails. [Lean plane criterion and parameter lift](PlaneContact.lean)

## A degree-58 test at a bad index prime

Take $G=X^2+30X-26$ and $F=X^{29}+G^{29}-1$. The full polynomial is irreducible. Both 2 and 5 are double roots modulo 23. The first digits $F(2)/23$ and $F(5)/23$ modulo 23 are 15 and 0, respectively. In the degree-58 point field the prime above the first residue has ramification index 2. The second residue lifts to one unramified prime of residue degree 2. The valuations at 23 of the polynomial discriminant, power-basis index, and field discriminant are 3, 1, and 1. The double residue with zero first digit contributes no field discriminant here. [PARI/GP certificate](check_field_disks.gp)

For every prime $p\equiv29\pmod{506}$ the same first digits occur. Indeed $506=\varphi(23^2)$ and $2,5,G(2)=38,G(5)=149$ are units modulo $23^2$. The derivatives at both centers also agree modulo 23 because $p$ is unchanged modulo both 23 and 22. The test at 2 therefore gives $23\mid\prod_g |\mathrm{Disc}(K_g)|$ for the section at every such exponent. This argument uses no height conjecture. The exact splitting and valuation above were calculated only at $p=29$.

## Rational polynomial graphs

Put $y=G(x)/D$ with $G\in\mathbb Z[X]$, $\deg G\ge2$ and $D\in\mathbb Z\setminus\{0\}$. The point fields are the root fields of $F=G^p+D^p(X^p-1)$. At a finite set of primes $q$ avoiding the leading coefficient of $G$, pick centers as above at which
$$
 F(a)\in P\setminus P^2,\qquad G(a)^{p-1}G'(a)+D^pa^{p-1}\in P.
$$
If $m_q$ centers have distinct geometric residues at $q$, then $\prod_q q^{m_q}$ divides the product of the absolute discriminants of the distinct point fields. In fact the derivative condition $F'(a)\in P$ already suffices, including at primes dividing $p$. For arbitrary integral $F$ of degree $d>0$, set $l=\operatorname{lc}(F)$ and $N(T)=l^{d-1}F(T/l)$. The new polynomial is integral and monic. At $q\nmid l$, sending a center $a$ to $la$ preserves distinct residues and the first nonzero digit. The original coordinate $T/l$ generates the same rational field. Lean proves the divisibility with canonical root fields. [Formal proof](NonmonicContact.lean)

For $G=51X^2+6X+10$, $D=2$ and $p=11$ there is one point field of degree 22. The first-order weights at $7,11,251$ are $2,2,1$. The valuations of the actual field discriminant are $2,22,1$. At 11 the derivative vanishes identically after reduction and the general derivative criterion applies. The [interpolation proof draft](critical-interpolation.md) supplies a uniform count by critical heights on moving curves of bounded degree. [PARI/GP certificate](check_tangent_contacts.gp)

## Counting primes of the actual critical fields

Let $b_i$ be integral generators of number fields $L_i$, with distinct minimal polynomials over $\mathbb Q$. Suppose the $b_i$ are roots of one $H\in\mathbb Z[X]$. Let $F\in\mathbb Z[X]$ have positive degree. In each $L_i$ take finitely many prime ideals $P$ satisfying
$$
 H'(b_i),\ \operatorname{lc}(F)\notin P,\qquad
 F(b_i)\in P\setminus P^2,\qquad F'(b_i)\in P .
$$
The product of their **full ideal norms** divides $D_F=\prod_j|\mathrm{Disc}(K_j)|$, over the distinct root fields of $F$ counted by rational factors. The selected primes can lie over the same rational prime in different fields. Lean also constructs the critical fields and integral generators from a monic $H$. [Critical-place theorem](CriticalPlace.lean)

To see why every residue degree counts, put $g_i=\minpoly(b_i)$. The conductor–different identity gives $g_i'(b_i)\mathcal O_{L_i}\subseteq\mathbb Z[b_i]$. Since $g_i$ divides $H$, the same holds for $H'(b_i)$. It follows that evaluation $\mathbb Z[X]\to\mathcal O_{L_i}/P$ is surjective whenever $H'(b_i)\notin P$. Two such primes with the same evaluation kernel in one field are equal. For every integer $z$ of the field, write $H'(b_i)z=f(b_i)$ and test membership using $f$. Across two distinct fields a shared kernel contains both minimal polynomials. Their product divides $H$, so the kernel must also contain $H'$, contrary to the hypothesis. The closed polynomial contacts therefore contribute disjoint centers with their full norms. This proof allows the rational prime to divide the index of the order generated by $b_i$ elsewhere in the same field.

For example, take $p=11$, $G=-X^2+3X+7$, $F=X^{11}+G^{11}-1$ and $H=X^{10}+G^{10}G'$. The degree-21 critical polynomial and the degree-22 section are both irreducible. The integral generator $\operatorname{lc}(H)b$ of the critical field has power-order index divisible by $7^{45}$, with exact valuation 45. There is one good prime over 7 of norm 7. The section field's discriminant has valuation one at 7. For the graph with denominator two in the preceding example the good critical prime instead has norm 49, producing valuation two. In these computations a nonmonic $H$ is converted to its monic integral normalization. At primes avoiding its leading coefficient $a$, the change $b\mapsto ab$ preserves local first-order tests after clearing the section as $a^{\deg F}F(T/a)$. Scaling the roots gives isomorphic rational point fields. [PARI/GP certificate](check_tangent_contacts.gp)

## A finite bound from the supplied relative inequality

Suppose in addition that $F'(b_i)=0$, $z_i=F(b_i)\ne0$, $w_i=1+z_i\ne0$ and $\operatorname{lc}(F)H'(b_i)\ne0$. Write $d_i=[L_i:\mathbb Q]$, $\Delta_i=|\mathrm{Disc}(L_i)|$ and
$$
 m_i(u)=\sum_{P\mid(u)}\log N P,\qquad
 E_i=B\frac{\log\Delta_i}{d_i}+C(1+\log d_i)^E.
$$
Use the supplied all-fields inequality $h(w_i)\le A\operatorname{rad}(w_i)+E_i$ at any available slope $0\le A<2$. Then
$$
 (2-A)\sum_i d_i h(w_i)\ \le\ A\log D_F+
 \sum_i\left[A\{m_i(\operatorname{lc}(F)H'(b_i))+2m_i(w_i)+d_i\log 2\}+2d_iE_i\right].
$$
The terms on the right only charge the prime support of a high power in $w_i$ once. The proof takes the exponent-one prime divisors of $z_i$ outside the support of $\operatorname{lc}(F)H'(b_i)$. Twice the prime support of $z_i$ is bounded by the sum of the log norm of $z_i$, those exponent-one weights and the discarded support. Moreover $\log |N(z_i)|\le d_i(h(w_i)+\log 2)$. The critical-place theorem now turns the sum of these weights into the bound $\log D_F$. [Lean proof](CriticalValueBound.lean)

## Fractional critical coordinates and values

Let $s$ be a common integer scale, $x_i=b_i/s$, and $F_s(T)=s^{\deg F}F(T/s)$. Suppose $F'(x_i)=0$ and $w_i-1=F_s(b_i)/c_i$, with $c_i$ a nonzero algebraic integer and $w_i\ne0,1$. Write $m(S)=\sum_{P\in S}\log NP$. Choose $J_i$ containing the primes dividing $c_i$, $s$, the leading coefficient of $F$, or $H'(b_i)$. Let $S(w)$ be the finite places where $w$ is a nonunit, including poles. Under the same field and generator conditions as above,
$$
 (2-A)\sum_i d_i h(w_i) \le A\log D_F+
 \sum_i \left[A\{2m(J_i)+2m(S(w_i))+d_i\log2\}+2d_i E_i\right].
$$
Indeed away from $c_i$, the sum of the orders of the numerator weighted by $\log NP$ is bounded by $d_i h(w_i-1)$. Locally, an inverse of $s$ modulo $P$ lifts to an inverse modulo $P^2$ using $u(2-su)$. The first-order digit then tests the original polynomial at a lift of $b_i/s$. This preserves the full residue norm and the field discriminants of the original section. [Fractional height bound](FractionalCriticalValue.lean) · [Integral lifts at each place](FractionalPlace.lean)

For any graph $y=G(x)/D$ of degree $g\ge2$, put $p=n+1$, $F=G^p+D^p(X^p-1)$, and $U=G^nG'+D^p X^n$. At each selected root $x$ of $U$ set
$$
 y=G(x)/D,\quad v=(G(x)-xG'(x))/D,\quad w=x^p+y^p=y^n v,\qquad
 J=nG'(XG'-G)+XGG''.
$$
Lean constructs the fields from the distinct rational factors of the integral normalization of $U$. Keep any set of these critical orbits with $xG(x)J(x)v\ne0$ and $w\ne1$. In the error inside the braces above one may use
$$
 2d_i\log|Dg\operatorname{lc}G|+
 4d_i\{h(x)+h(G(x))+h(J(x))+h(y)+h(v)\}+d_i\log 2 .
$$
Here $h$ is absolute logarithmic height. This follows from $XG U'-nG U=G^nJ$, $\operatorname{lc}U=g(\operatorname{lc}G)^p$, and $m(S(f))\le2d_i h(f)$. In particular, the coefficient denominator enters the first term only once. Comparing the aggregate critical height and the field-discriminant errors uniformly remains a separate global estimate. [Canonical graph theorem](FractionalGraph.lean)

For $p=29$ take $y=1-x+m(x-1/2)^2$. At $x=1/2$ the critical value $w$ equals $2^{-28}$ for every $m$. Taking $D=4$ as above, the floor of $\log_2|1+F_s(b)|$ is 3479 for $m=1$ and 5161 for $m=2$, with $s=\operatorname{lc}U$. Each section has an irreducible factor of degree 58. The maximal-order discriminant valuations at $5,43,113,127$ are exactly one for both fields. These are four simple primes of $w-1$ retained at both critical points. [PARI certificate](check_conic_pencils.gp)

## Reproduction

From `notes/uniform-fermat/lean` in the repository, with the pinned mathlib dependency, run

```sh
m=../../fermat-minimum-degree/mirimanoff
d=../../fermat-minimum-degree/conic-exclusion
out=.lake/build/lib/lean
lake build UniformFermat.Input Mathlib.NumberTheory.NumberField.Cyclotomic.Basic Mathlib.Tactic
lake build Mathlib.NumberTheory.NumberField.Discriminant.Different Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.FieldTheory.Finite.Basic Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.Algebra.Polynomial.Taylor
for name in ContactDiscriminant GeometricContact CriticalResidues; do
  lake env lean -R "$d" -o "$out/$name.olean" "$d/$name.lean" || exit 1
done
lake env lean "$d/PlaneContact.lean"
for name in CriticalPrimeWeight CriticalFactors CriticalSpecialization LineFieldDiscriminant; do
  lake env lean -R "$m" -o "$out/$name.olean" "$m/$name.lean" || exit 1
done
lake env lean -R "$m" -o "$out/LargePointField.olean" "$m/LargePointField.lean"
lake build Mathlib.RingTheory.Polynomial.IntegralNormalization Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification Mathlib.RingTheory.RamificationInertia.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Algebra.GCDMonoid.Finset Mathlib.RingTheory.Polynomial.UniqueFactorization
for name in CuspTangentPower TangentSection NonmonicContact CriticalPlace CriticalValueBound FractionalPlace FractionalCriticalValue FractionalGraph; do
  lake env lean -R "$d" -o "$out/$name.olean" "$d/$name.lean" || exit 1
done
gp -fq -s 200M "$d/check_tangent_contacts.gp"
gp -q -s 200M "$d/check_field_disks.gp"
gp -fq -s 100M "$d/check_conic_pencils.gp"
```
