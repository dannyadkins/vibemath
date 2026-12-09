# Locating the known rational classes at exponent 29

Put $K=\mathbb Q(\zeta_{29})$, $\lambda=1-\zeta_{29}$ and $A_r=\operatorname{Jac}(v^{29}=t(1-t)^r)$. The standard conjugate pair on the Fermat curve maps to a degree-two divisor on this cyclic quotient. Subtract twice the point at infinity to obtain $G_r\in A_r(\mathbb Q)$.

**Computer-assisted proof draft.** For $r=2,3,4,8$ the largest $j$ for which $G_r$ is $\lambda^j$-divisible in $A_r(K)$ modulo $\lambda$-primary torsion is **four**. For $r=3,4,8$ its primitive class accounts for character 24 in the first descent. To prove rank one by higher descent, the remaining four characters to exclude from the Mordell–Weil image are precisely 16, 18, 20 and 22. Rank one on any of those three factors would exclude degrees six and twelve on the Fermat curve under the odd-class-number hypothesis in the [degree classification](../twentynine/higher-divisors.md). Neither the rank nor the exact minimum follows from the computations here. [Rank criterion](rank29.md)

There is a separate conclusion for actual divisors. Let $Y=F_{29}/S_3$, with rational centers $C,W$ at the cusp and the cube-root orbit. For a rational effective divisor $D$ on $Y$ of degree one or two, let $D_0$ be the sum of the centers of its geometric residue disks at 29, with multiplicities. Write $E_r=(f_r)_*\pi^*(D-D_0)$ on $A_r$, where $\pi:F_{29}\to Y$ and $f_r(x,y)=(x^{29},xy^r)$ on $x^{29}+y^{29}=1$. Then $\lambda^{10}$ divides $E_r$ for degree one and $\lambda^8$ divides it for degree two in $A_r(K)$. At 173 a rational point in the $W$ disk must reduce to $W$ itself. One in the $C$ disk must reduce to a cusp image, including the fourteen images of nonstandard cusps. These statements on $Y$ use no rank or class-number conjecture. [Disks and cuspidal descent](../twentynine/cuspidal-descent.md)

## Three extra powers on reduction

Let $p=29$, $O=\mathbb Z_p[\zeta_p]$, $M=A_r(K)\otimes\mathbb Z_p$, $\Delta=\operatorname{Gal}(K/\mathbb Q)$, and let $\chi$ be the Teichmüller character. The group $T$ of $\lambda$-primary torsion in $M$ is $A_r[\lambda^3]$. Its invariant part is the rational cusp line $A_r[\lambda]$, because its three successive characters starting at the socle are $0,-1,-2$. In the torsion-free quotient write $j$ for the exact depth of a nonzero rational class. Shu's descent gives $j\bmod 28$ in $\{4,6,8,10,12\}$ with the further possibility 14 for $r=2$. Characters in this note are indexed modulo 28. [Prior depth argument](../twentynine/cyclotomic-depth.md) · [Shu, Theorem 4.16](https://arxiv.org/pdf/1809.09285) · [McCallum and Tzermias, §2](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf)

Replace $\lambda$ by its $\chi$-component $\varpi=28^{-1}\sum_{a}\chi(a)^{-1}\sigma_a\lambda$ in $O$. It agrees with $\lambda$ modulo $\lambda^2$, hence generates the same ideals. If $E$ is the rational class, taking the $\chi^{-j}$-component of a lift of its primitive quotient gives
$$E=\varpi^j y+c,\qquad y\in M^{\chi^{-j}},\quad c\in A_r[\lambda].$$
Reduction at a prime of good residue characteristic $q\ne29$ always refers to the $p$-primary part when applied to $M$.

Suppose $q\equiv-1\bmod29$, with residue field $\mathbb F_{q^2}$ in $K$. The projected Kummer class of $y$ with coefficients in $T_pA_r/\lambda^3T_pA_r$ vanishes on local Frobenius there. To see this, the Tate module is free of rank one over $O$ by full cyclotomic multiplication. Its quotient by $p$ identifies with $A_r[p]$. Its socle $\lambda^{27} A_r[p]$ is rational, so the top graded piece has character $-27=1\bmod28$. The next two pieces have characters 2 and 3, because $\sigma_a(\lambda)/\lambda\equiv a\bmod\lambda$. The three-step quotient is constant over $K$, by multiplying by $\lambda^{25}$ on $A_r[p]$ and using the rationality of $A_r[\lambda^3]$ over $K$. Its action over $\mathbb Q$ factors through $\Delta$ and splits into those three characters.

The usual $p$-adic Kummer map is $\Delta$-equivariant. Identify each constant $G_K$-coefficient line of weight $b$ with $\mu_p$, changing the character by $1-b$. The components are then Kummer elements of $K^\times/K^{\times p}$ of weights $-j, -j-1,-j-2$. At good primes away from $p$ they are unramified, since division by $p$ is étale on the abelian scheme. The cyclic factors have good reduction away from $p$. Regularity of 29 therefore represents each by a unit away from the unique prime over $p$. The only odd character of this group modulo $p$th powers is that of $\mu_p$, of weight one. Indeed the quotient by ordinary units has trivial conjugation action, and conjugating an ordinary unit changes it by a root of unity. Thus the odd component vanishes for the displayed values of $j$. Each even component has a representative from the real subfield modulo powers, by taking its conjugation norm and inverting two modulo $p$. Its reduction is in $\mathbb F_q^\times$, where every element is a $p$th power. All three components vanish locally.

For a finite field the Kummer identification of the $p$-primary points with $T_pA_r/(\mathrm{Fr}-1)T_pA_r$ takes the projected cocycle to reduction modulo $\lambda^3$. This follows from the connecting homomorphism for $0\to T_pA_r\to V_pA_r\to A_r[p^\infty]\to0$, since $\mathrm{Fr}-1$ is invertible on $V_pA_r$. Hence $\widetilde y$ is divisible by $\lambda^3$, and $\widetilde E-\widetilde c$ by $\lambda^{j+3}$.

## A common division field at every regular exponent

The preceding argument gives a uniform statement for the full Mordell–Weil group. Let $p\ge11$ be regular, $K=\mathbb Q(\zeta_p)$, $K^+$ its real subfield, and put
$$
L=K\bigl(u^{1/p}:u\in\mathcal O_{K^+}[1/p]^\times\bigr).
$$
For every $1\le r\le p-2$ in the untwisted family and every $P\in A_r(K)$, **all the $\lambda^3$-division points of $P$ belong to $A_r(L)$**. The same field works for all the factors and does not require computing their ranks. In particular, at every rational prime $q\ne p$ for which $f=\operatorname{ord}_p(q)$ is even, the reduction of every $K$-point is $\lambda^3$-divisible in $A_r(\mathbb F_{q^f})$. For fixed $p$, the proportion of nonzero residue classes modulo $p$ covered by this statement is $1-2^{-v_2(p-1)}$.

Here are the extra steps for this generalization. The $p$-adic Kummer map followed by projection to $V=T_pA_r/\lambda^3T_pA_r$ factors through $M/\lambda^3M$. The projection detects the usual $\lambda^3$-division obstruction on restriction to any extension of $K$. Indeed reducing first modulo $p$ gives the cocycle of a $p$-division point. Multiplying that point by $p/\lambda^3$ gives a $\lambda^3$-division point, with kernel $\lambda^3 A_r[p]$ on coefficients. For every exponent here $V$ is constant over $K$ with the same three weights $1,2,3$ as above. These facts use full cyclotomic multiplication, the rational cusp kernel and $A_r[\lambda^3]\subset A_r(K)$.

By Shu's Theorem 4.16 at twist one, all the characters of $M/\lambda M$ have representatives $i$ satisfying $(p-1)/2\le i\le p-3$. The descent evaluation is a rational function, so the action on its image has the ordinary unit characters. For $a=0,1,2$, multiplying representatives by $\varpi^a$ surjects onto $\lambda^aM/\lambda^{a+1}M$ and shifts the weights by $a$. Thus every character of the source $M/\lambda^3M$ has a representative $w=i+a$ with $4\le w\le p-1$. Here $p-1$ represents zero. In particular weights $1,2,3$ are absent. The source and $V$ are both killed by $p$, and $\Delta$ has order prime to $p$, so these character calculations apply directly to the full representations.

For a weight $w$ in the source, the three global Kummer elements have weights $w+1-b$, $b=1,2,3$. None is one modulo $p-1$. Regularity and good reduction put them in the group of $p$-units modulo $p$th powers as above. Every odd component therefore vanishes, and every even component has a representative that is a $p$-unit of $K^+$ by the conjugation norm. Adjoining the roots in $L$ kills all three obstructions. The whole kernel $A_r[\lambda^3]$ is defined over $K$, giving the claim for every division point. The field $L$ is finite by finite generation of the unit group. When $f$ is even, the residue field in $K^+$ has size $q^{f/2}$. Its multiplicative group has order prime to $p$, so each of these real units is a local $p$th power by Hensel's lemma. This proves the reduction assertion. The proportion follows by counting the subgroup of odd order in $(\mathbb Z/p)^\times$. [Shu, Lemma 4.15 and Theorem 4.16](https://arxiv.org/pdf/1809.09285) · [Rationality of the third kernel](https://archive.math.arizona.edu/wmc/Research/McCallumTzermiasFinal.pdf)

### Two radicals for each generator

There is a smaller explicit field. Let $S_r$ be the even index set in Shu's Theorem 4.16 for the chosen untwisted factor, and let $U_e$ be a cyclotomic unit class spanning the regular-prime even character $e$, as in his Lemma 4.10. Then the common division-field assertion for that factor holds already over
$$
K\bigl(U_e^{1/p}: e\in S_r\cup\{i-2:i\in S_r\}\bigr).
$$
To see this, choose eigenvector lifts $y_i\in M$ of a basis of $M/\lambda M$ using the tame idempotents. The actual indices form a subset of $S_r$. Nakayama's lemma gives generation over $O$. For a single $y_i$ the three possible Kummer weights are $i,i-1,i-2$. As $i\ge(p-1)/2$ and $p\ge11$, the odd component vanishes and both even indices are nonzero. The valuation of a $p$-unit at the unique prime over $p$ has trivial character, so both surviving lines are represented by ordinary units. Each such character space is spanned by $U_e$ at a regular exponent. Therefore the projected cocycle for $y_i$ vanishes after adjoining just $U_i^{1/p},U_{i-2}^{1/p}$. The Kummer map over $K$ commutes with the cyclotomic endomorphisms; its finite projected target also respects $O$-linear combinations. Vanishing on the generators suffices. This proof does not require the $p$-adic eigenvector lifts themselves to be algebraic points: the projected map factors through the finite quotient $M/\lambda^3M$.

At 29 the indices needed simultaneously for $r=3,4,8$ are $14,16,18,20,22,24,26$. Adding $r=2$ includes index 12. This bounds the fields for a higher descent explicitly even before the Mordell–Weil character subspaces are known. [Shu, Lemma 4.10, Proposition 4.14 and Theorem 4.16](https://arxiv.org/pdf/1809.09285)

## The exact depth of the reference class

For $q=173,347$, write $m=(q+1)/29$. The Hermitian curve $U^{q+1}+V^{q+1}=1$ maps to $F_{29}$ by $(U,V)\mapsto(U^m,V^m)$. Its tangent at a rational point $(a,b)$ over $\mathbb F_{q^2}$ is $1-a^qU-b^qV$ and meets the curve there with multiplicity $q+1$, by substitution in the equation. More generally the tangent at a geometric point has intersection divisor $qP+\mathrm{Fr}_{q^2}(P)$. Comparing these divisors with a fixed tangent gives $\mathrm{Fr}_{q^2}=-q$ on the Jacobian, hence on the cyclic quotients by surjectivity of pushforward. This makes the $p$-primary part of $A_r(\mathbb F_{q^2})$ a cyclic $O$-module of length 28, since $p$ divides $q+1$ exactly once.

Take $t_0\in\{3,4,2\}$, choose $a_0^{29}=t_0$, $b_0^{29}=1-t_0$ in $\mathbb F_q$, then choose $a^m=a_0,b^m=b_0$ in $\mathbb F_{q^2}$. These last roots exist since $m\mid q+1$. Norming the tangent function down to the cyclic quotient gives a function $f_Q$ of divisor $(q+1)(Q-I)$ where $Q=(t_0,a_0 b_0^r)$. All $q+1$ simple poles at infinity map to $I$. Thus $f_Q$ evaluates the Tate pairing with $m(Q-I)$ after raising to $(q^2-1)/29$. In particular a nonzero base-generator logarithm modulo 29 detects a nonzero class in the 29-primary group.

The first norm polynomial is $\operatorname{Res}_z(z^m-A,(1-z)^m-B)$. At an affine point $(x,y)$ evaluate it at $(a_0^q\zeta^{-ru}x,b_0^q\zeta^u y)$ and multiply for $u=0,\ldots,28$ to obtain the second norm. The action $\sigma:v\mapsto\zeta v$ is induced by $x\mapsto\zeta x$. Evaluating $(1-\sigma)^k$ of a divisor amounts to taking the signed binomial difference of the logarithms of the translates. For $k>0$ the fixed support at infinity cancels. With $t_0=3$ one obtains the following digits at $k=19$.

| $q$ | $r=2$ | $r=3$ | $r=4$ | $r=8$ |
|---:|---:|---:|---:|---:|
| 173 | 21 | 4 | 5 | 12 |
| 347 | 24 | 17 | 14 | 22 |

Since $\lambda c=0$, each nonzero digit implies $19+j+3<28$. The old list now forces $j=4$. The positive rank of $G_r$ was already known from its 2-adic logarithm. Its primitive image has character $-4=24$, and the distinct characters in Shu's list have multiplicity one.

## Comparing a divisor with its centers

At primes split in $K$, the finite module is cyclic of length $h=v_\lambda(\pi_q-1)$, with $\pi_q$ a Jacobi-sum Frobenius. If $b_i$ counts the nonzero $t,1-t$ for which the logarithm of $t(1-t)^r$ is $i\bmod29$, then $\pi_q=-\sum_i b_i\zeta^i$, up to conjugation. Expand at $\zeta=1-\lambda$ modulo $29$. The constant term of $\pi_q-1$ vanishes there and the first nonzero binomial moment detects $h$ whenever $h<28$. Taking traces of the first two powers on the four factors independently counts rational and quadratic places of $Y$. [Quotient isogeny](../twentynine/permutation-quotient.md) · [Frobenius eigenvalues](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1D332AE4B40CD23A866D796D8390F15F/S0008439500007888a.pdf/fermat-jacobians-of-prime-degree-over-finite-fields.pdf)

At 59 the prior cuspidal descent gives $\widetilde E_r=0$ and all four lengths are three. Since $j\ge4$, reduction kills $\varpi^j y$. It is injective on $A_r[\lambda]$, so $c=0$. The same argument clears the $p$-part if $E_r$ is torsion. For a nontorsion class, the local obstruction to divisibility of $y$ by $\lambda$ is read off from Shu's first descent in the unit character $-j$. This character is distinct from the torsion character 26. For a tested index $i$ use the representative $\prod_{a=1}^{28}(1-\zeta^a)^{[a^{-i}]_{29}}$, where brackets choose residues in $1,\ldots,28$. It has character $i$ modulo $29$th powers. A nonzero power-residue digit certifies that it spans the one-dimensional global unit line and that the line stays nonzero in the local field. The kernel of reduction at a good prime is pro-$q$, so the resulting reduction of $y$ is primitive. If its finite module has length $h>j$, then $\varpi^j\widetilde y$ cannot vanish.

| $q$ | Residue degree in $K$ | $h$ | Excluded $j$ | Nonzero unit digit | Degree of $D$ |
|---:|---:|---:|---:|---:|---|
| 1741 | 1 | 5 | 4 | 4 | 1 or 2 |
| 7 | 7 | at least 7 | 6 | 15 | 1 or 2 |
| 16,040,191 | 1 | 9 | 8 | 10 | 1 |

At 7 the Frobenius for the degree-seven residue field commutes with rational Frobenius, so its cyclotomic scalar is fixed by $\sigma_7$. Its difference from one is nonzero by the Weil bound and has positive valuation since $A_r[\lambda]$ is rational. The extension of $K_\lambda^{\langle\sigma_7\rangle}$ to $K_\lambda$ is totally ramified of degree seven, giving the asserted multiple of seven.

In each row cuspidal power classes force $\widetilde D=\widetilde D_0$. At 1741 the enumeration covers 1,630 rational points, all their unordered pairs with repetition, and 1,499,648 quadratic places. Only $2C,C+W,2W$ survive their respective classes. At 16,040,191 it covers 16,085,465 rational points, with only the two respective centers surviving. The case of 7 was checked in the [cuspidal descent](../twentynine/cuspidal-descent.md). Excluding successive exact depths gives the stated divisibilities. Divisibility descends from the completion to $A_r(K)$ because the cokernel of multiplication by a power of $\lambda$ is killed by a power of 29.

## Residues at the two Hermitian primes

For degree one, digits of orders $k\ge15$ must vanish on $E_r$ at either Hermitian prime, since $10+3+15=28$. For degree two the threshold is 17. The centers have reference profiles zero and $3G_r$ respectively in positive orders. Every cusp maps to a branch point on the cyclic quotient fixed by $\sigma$.

For each quotient point the determinant of multiplication by the homogenized norm polynomial computes the product over its six ordered lifts. Use the monic equations $Z^3-sZ^2+bZ-c=0$ and $X^2-(s-Z)X+(Z^2-sZ+b)=0$ and put $Y=s-Z-X$. This counts ramified orderings with multiplicity. The homogenizing factors cancel from positive differences. A probe with intersecting support is skipped. The certificate also compares the determinant against six individual evaluations on triples over the prime and quadratic fields, including their zero loci.

For rational points at 173 only the fifteen cusp images and $W$ survive in their respective disks. At 347 the cusp list has one additional triple $(s,b,c)=(1,67,260)$; the cube-root list again contains only $W$. At 173 all 174 rational points and 24,566 quadratic places enter the degree-two test. Rational probes let the Frobenius conjugate contribute minus the logarithm at inverse roots of unity modulo 29. The following counts give the survivors in each class.

| Residue divisor | $2C$ | $C+W$ | $2W$ |
|---|---:|---:|---:|
| Pair of rational points, allowing repetition | 131 | 27 | 19 |
| Quadratic closed point | 28 | 29 | 34 |

Among the pairs of rational points with repetition, the numbers of doubles are 15, zero and one respectively. In particular, a global quadratic point in the mixed class has a field unramified at 173. A ramified quadratic specialization would give a double rational point there. Its field also splits at 1741 by the split enumeration. Existence of a global noncentral quotient point remains open.

## Reproduction

Use Python with NumPy and python-flint. The two split enumerations may take several minutes. The Lean file proves the finite-difference identity for an arbitrary additive pairing, the vanishing criterion in a truncated module, and the implications for admissible depths. The geometric and Kummer arguments above are manuscript proofs.

~~~sh
python depth_primes29.py
python quadratic_split29.py 1741 --jobs 6
python split_cusps29.py 16040191 --jobs 6
python hermitian_tate29.py
python hermitian_pairs29.py --jobs 6
lake env lean GoodPrimeDepth.lean
~~~
