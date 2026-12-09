# Which critical points can support a rational split of the Fermat line?

Let $p\ge11$ be prime, $n=p-1$, $P=(X^p+(1-X)^p-1)/p$, and $R$ its monic residual polynomial after the linear and sixth-root factors have been removed. The following unconditional proof draft gives a sparsity criterion for Mirimanoff irreducibility. It also audits the lower discriminant bound in the [large-prime proof](dominant-factor.md) at individual factors and at primes where several critical points can specialize together.

**Restriction on every rational factorization.** Suppose $R=fg$ is a nontrivial monic rational cut, with $d=\deg f\le\deg g$. Both factors are integral. For a polynomial $h$ write $h^*(T)=(1+T)^{\deg h}h(T/(1+T))$. For $m\mid n$, $m\ne2$, choose a primitive $m$th root $\zeta_m$. Count $\varphi(m)$ once if the two algebraic integers $f^*(\zeta_m),g^*(\zeta_m)$ have a common prime ideal divisor. Let $L$ be the sum of these counts. Then
$$
            L\ \ge\ p-2d+2d^2/p-O\big(\tau(n)^2\log(2p)\big).        \tag{1}
$$
Here $\tau$ counts positive divisors. In particular along any sequence of reducible exponents the lower limit of $L/p$ is at least **one half**. If the smaller factor has degree $o(p)$, the ratio tends to one. This counts geometric roots of unity by their exact orders. It gives a condition on prospective factors without requiring any bound on the valuation at a single bad prime.

The same asymptotic bounds, with error $o(p)$, hold counting only orders supporting a common prime above a rational prime $q\nmid6n$ larger than $(p d\log p)^{1/4}/\log\log p$. At these primes the local quadratic at the critical center must split over its unramified center field. Consequently the set of *possible* split orders can be computed independently of a putative rational factorization. A uniform upper bound strictly below half the roots would suffice for eventual irreducibility. Proving such an upper bound remains open.

## The integral quotient that measures a cut

Set $H=(T^n-1)/(T+1)$ and $A=\mathbb Z[T]/H$. For monic $f$ and nonzero $g$ with $(f,g)$ containing $P'$, there is an isomorphism of rings
$$
          \mathbb Z[X]/(f,g)\ \simeq\ A/(f^*,g^*).                     \tag{2}
$$
It works integrally, including the primes dividing $n$. Indeed $P'=X^n-(1-X)^n$ has $P'(1)=1$, so $1-X$ is a unit on the left. On the right $f^*(-1)=(-1)^{\deg f}$, so $1+T$ is a unit. The substitutions $T=X/(1-X)$ and $X=T/(1+T)$ are inverse and $P'=(1-X)^{n-1}H(T)$ after substitution. The two other relations transform by unit factors. For a rational cut of $R$, differentiating $P=hfg$ puts $P'$ in $(f,g)$. For a monic factor $f$ of $P$, differentiating $P=fh$ puts $P'$ in $(f,f')$ as well.

If $f,g$ are coprime over $\mathbb Q$, the group in (2) has order $|\operatorname{Res}(f,g)|$. Multiplication by $g$ on the power basis modulo the monic $f$ presents the group and its determinant is the resultant (triangularize over a splitting field, counting roots with multiplicity). For $g=f'$ this gives the absolute polynomial discriminant.

Put $B=\prod_{m\mid n,\ m\ne2}\mathbb Z[\zeta_m]$. The evaluation inclusion $A\hookrightarrow B$ has index
$$
 J_n=\frac1n\prod_{\ell^a\parallel n}\ell^{\sum_{j=1}^a n/\ell^j},
$$
where the product is over prime powers exactly dividing $n$. The determinant formula for the full cyclotomic order gives the numerator. Splitting off $T+1$ contributes $|H(-1)|=n$. In particular $J_n$ is supported on $n$ and $\log J_n\ll n(1+\log\log(3n))$. For this estimate bound $\sum_{\ell\mid n}\log\ell/(\ell-1)$ by splitting at $\log(3n)$, using the elementary Chebyshev bound on the initial sum and $\sum_{\ell\mid n}\log\ell\le\log n$ on the tail. [Mahatab and Sampath, determinant of the cyclotomic Chinese remainder map](https://arxiv.org/abs/1401.7696)

Write $u=f^*$ and $v=g^*$. For a finite quotient let
$$
 D=[A:uA+vA],\qquad
 C=[B:uB+vB]=\prod_{m\mid n,\ m\ne2}
    N\big((u(\zeta_m),v(\zeta_m))\big).
$$
Both are positive integers and
$$
        D\mid C\mid J_nD,\qquad
        C=\operatorname{content}_Y\operatorname{Res}_T(H,u+Yv).         \tag{3}
$$
For the content identity, fix a rational prime $q$ and extend its valuation with $v_q(q)=1$. The Gauss valuation of each linear polynomial $u(\zeta)+Yv(\zeta)$ is the smaller coefficient valuation. By multiplicativity their product has valuation the sum over all embeddings. A prime of ramification index $e$ and residue degree $s$ supplies $es$ embeddings and each coefficient valuation is divided by $e$. Its resulting weight is $s$ times the smaller ideal valuation, exactly the exponent in $C$. This works at ramified primes. For $D\mid C$, the matrix of multiplication by $u+Yv$ has every coefficient column in the lattice $uA+vA$. Express it as an integral basis matrix for that lattice times a polynomial matrix. Its determinant is coefficientwise divisible by $D$, and equals the displayed resultant. Finally $uA+vA\subseteq uB+vB\subseteq B$ and $[B:uA+vA]=J_nD$, proving the other divisibility. The direction of each divisibility matters at the order primes.

There is also a direct description after the critical polynomial splits with unit root differences. For any commutative ring $S$, if $\prod_i(X-a_i)\in(f,g)$ and all $a_i-a_j$ for $i\ne j$ are units, then
$$
       S[X]/(f,g)\simeq\prod_i S/(f(a_i),g(a_i)).
$$
Interpolate the two coefficients in a representation $h(a_i)=u_i f(a_i)+v_i g(a_i)$ simultaneously. The remainder vanishes at every node, hence is divisible by their product. This proves injectivity and ordinary interpolation gives surjectivity. [Lean checks the ring equivalence, the determinant divisibility, and the derivative membership assertions](CriticalQuotient.lean)

## A lower bound for each factor discriminant at all primes

Let $f$ be a monic factor of $R$, and now put $g=P/f$, including the standard factors. Define $u=f^*$, $v=g^*$, and $C$ as in (3). Each $u(\zeta_m)$ is nonzero because $f$ and $P'$ are coprime. Then the integer
$$
      E_f=\frac{|\operatorname{Res}(H,u)|}{C}
      =\prod_{m\mid n,\ m\ne2}
         \frac{|N(u(\zeta_m))|}{N((u(\zeta_m),v(\zeta_m)))}
$$
satisfies $E_f\mid |\operatorname{disc}f|\mid J_n E_f$. In fact
$|\operatorname{Res}(H,u)|=|\operatorname{Res}(f,P')|$: the $n-1$ derivative roots are $\zeta/(1+\zeta)$ with $\zeta\ne-1$, its leading coefficient is $n$, and $|\prod_{\zeta\ne-1}(1+\zeta)|=n$. Evaluating $P'=f'g+fg'$ on $f$ gives $|\operatorname{Res}(f,P')|=|\operatorname{disc}f|D$. Apply (3). Thus at each prime ideal the guaranteed exponent is the positive part of $v(u)-v(v)$, times residue degree. Equality holds at every rational prime outside $n$.

For a version independent of factorization, in the field of each primitive $m$th root with $m\mid n$, $m\notin\{2,3\}$, put
$$
            w_m=P^*(\zeta_m)=\frac{1-(1+\zeta_m)^n}{p}.
$$
This is a nonzero algebraic integer by the homogeneous expression on the left. Let $S_p$ be the product of the ideal norms at *all* places with $v(w_m)=1$, taken once in each such field. With $b=1,2$ according as $p=5,1\bmod6$, one has
$$
 \frac{S_p}{3^{\mathbf1_{b=1}}}
      \ \Big|\ \prod_{f\mid R\ {\rm irreducible}}|\operatorname{disc}f|.        \tag{4}
$$
At a first valuation exactly one factor of $P^*$ has valuation one. For a residual factor this contributes to $E_f$ above. The homogeneous standard factors evaluate to $\zeta_m,-1,\Phi_3(\zeta_m)^b$. A square standard factor cannot take a first valuation. For $b=1$, the product of the absolute norms of $\Phi_3(\zeta_m)$ is three by its resultant with $T^n-1$, omitting $-1$ where its value is one. The one standard contribution of three really occurs at $m=1$ since $3\nmid n$ and $v_3(2^n-1)=1$.

The integer in (4) also divides the product of the **field** discriminants. A prime $q\mid n$ cannot contribute to $S_p$. Indeed positive valuation forces $(1+\zeta_m)^{n/q}\equiv1$ there, and raising a principal unit to its $q$th power makes the valuation of its difference from one at least two. At every contributing $q$ the cyclotomic base is therefore unramified, $q$ is odd, and $P'$ has simple distinct geometric zeros. In a unit chart around the contributing critical point $a$ the constant term of $P(a+T)$ has valuation one, the linear term vanishes, and its quadratic coefficient is a unit. The local quadratic factor is Eisenstein over the unramified center field. Its different exponent is one there. Its residue field has degree $[\mathbb F_q(\bar\zeta_m):\mathbb F_q]$ because $a=\zeta_m/(1+\zeta_m)$ is an invertible change of residue coordinate. Distinct primitive roots of all orders dividing $n$ reduce distinctly at $q\nmid n$; one closed center corresponds to one prime in the primitive-root field. These observations also cover $q=p$, and $q=3$ after removing the standard contribution. [Local quadratic proof](critical-index.md#a-local-formula-including-the-exponent-prime)

## Why a split needs so many orders

Write $A_0=m(X+Y-1)>0$ for logarithmic Mahler measure and $m_f=m(f)$. The [archimedean cut estimate](factor-resultant.md#from-the-derivative-to-the-resultant), before replacing $m_f/d$ by a constant, gives for $d=\deg f\le\deg g$
$$
 \log |\operatorname{Res}(f,g)|\ge
 (p-2d)m_f+d^2A_0-O(d\log p).
$$
Indeed its derivative product has logarithm within one of $(p-2)m_f-2b\log G(0)$ after division by the standard factors, with $G(0)\le p$. Subtract the factor discriminant upper bound in that proof. The same work gives $m_h>c\deg h$ for either block, $c=\log(6/5)$, and $m_f+m_g\le p A_0$. The last inequality also follows from Jensen on the circle, $|P(z)|\le(3/p)\max(1,|1-z|)^p$.

For each $m$, evaluation at all primitive roots gives, for either block $h$,
$$
 \log|N(h^*(\zeta_m))|\le \varphi(m)m_h+(\deg h)\log\|\Phi_m\|_1 .
$$
Indeed each root $\alpha$ of $h$ contributes the homogeneous cyclotomic value at $(\alpha,1-\alpha)$ with absolute value bounded by $\|\Phi_m\|_1\max(|\alpha|,|1-\alpha|)^{\varphi(m)}$. The sum of $\log\max(1,|\alpha|,|1-\alpha|)$ is exactly $m_h$ by the six-element orbits on the line. Put $E_n=\sum_{m\mid n}\log\|\Phi_m\|_1$. In the Möbius product for $\Phi_m$, a factor $1-T^j$ costs coefficient norm two and a reciprocal costs at most $m+1$ after truncation through degree $m$. Thus $E_n\le\tau(n)^2\log(2n+2)=n^{o(1)}$, since $\sum_{m\mid n}2^{\omega(m)}=\prod_{\ell^a\parallel n}(1+2a)\le\tau(n)^2$.

By (3), only the counted orders are needed to bound the resultant. Using the norm bound first for $f$ and then for $g$ gives
$$
        \log|\operatorname{Res}(f,g)|\le (L+E_n/c)\min(m_f,m_g).
$$
Divide the archimedean lower bound by the same minimum. It is at least $cd$ and at most $pA_0/2$. The two positive terms contribute at least $p-2d$ and $2d^2/p$, respectively. This proves (1), including the secondary term $2(d-p/2)^2/p$ above $p/2$. [Lean checks the finite comparison](CriticalQuotient.lean)

To discard the stated primes, use the [cut-resultant bounds at small primes](critical-index.md#bounding-all-deep-torsion-pairs-at-one-auxiliary-prime). Those over $6n$ cost $O(p\log p)$ in total, and the others up to $Y$ cost $O(Y^4/\log(2Y))$. The unconditional lower bound $d\gg(p/\log^2 p)^{1/3}$ makes their sum $o(pd)$ at the displayed $Y$. After division by the smaller Mahler measure this costs $o(p)$. At a retained prime, a common zero of the two factors requires a split even-depth quadratic disk, since an irreducible local quadratic belongs entirely to one rational block. This proves the large-prime assertion.

## A finite bound after removing the primes dividing $6n$

Let $W$ be the contribution to $\log|\operatorname{Res}(f,g)|$ from $q\mid6n$, and $a_q=v_q(n)$. Then
$$
 \frac Wd\le
 \sum_{q\mid6n}(a_q+2)\log q+
 \frac{\log3}{2}\sum_{\substack{q\mid n\\q\ge5}}\varphi(n/q^{a_q}).       \tag{5}
$$
To see this, work over the maximal unramified extension of $\mathbb Q_q$ and fix a root of $f$. Only roots of $g$ with the same residue contribute. In the [Newton polygon calculation](order-primes.md) each outer layer of width $\ell$ has valuation $1/\ell$ relative to the common center and forms a single orbit. It lies entirely in one block. For a fixed root in another layer the sum of valuations of differences with its $\ell$ roots is at most one, by the unequal slopes. At the tied dyadic layers the cross-differences all have valuation $1/3$ and each layer has three roots. There are at most $a_q$ outer layers.

If the fixed root is outer, its differences with the inner block cost at most two in total. The odd quadratic or dyadic pair has at most two roots, and at a nonstandard ternary cubic the first outer width is at least six. At a standard center the removed roots cost zero. For a fixed inner root, a nonstandard ternary cubic is one orbit, and a split dyadic pair has difference valuation two. The remaining case is a split inner pair at $q\ge5$. Its difference has valuation $s/2$, where $s=v_q(1+\zeta-\eta)$ for two $(n/q^{a_q})$th roots of unity. The nonzero algebraic integer $1+\zeta-\eta$ has absolute value at most three at every embedding. Its norm gives $s\log q\le\varphi(n/q^{a_q})\log3$. At $q=3$ with $a_q=0$ the only possible nonstandard quadratic has depth one and cannot split. Sum these bounds over the $d$ roots to obtain (5).

There is also a uniform sublinear bound for $W/d$ that uses no lower bound on $d$. For the odd deep pair just considered, the [Frobenius resultant bound](critical-index.md#bounding-all-deep-torsion-pairs-at-one-auxiliary-prime) gives $(s-1)\log q=O(q^3)$. Its proof applies to every pair of prime-to-$q$ roots of unity. Thus each term coming from a split odd inner pair costs $O(\min(n/q,q^3+\log q))=O(n^{3/4})$. There are at most $\log_2 n$ primes dividing $n$, and the first sum in (5) is $O(\log(2n))$. This gives $W/d=O(n^{3/4}\log(2n))$.

For a finite certificate, let $\mathcal M$ contain the orders admitting a split double-root disk at an ordinary prime $q\nmid6n$. Write $L_0=\sum_{m\in\mathcal M}\varphi(m)$, $E_0=\sum_{m\in\mathcal M}\log\|\Phi_m\|_1$, and put $T_0=1$ at $p\equiv5\bmod6$, $T_0=n/6$ otherwise. The archimedean estimate with its errors retained and the ordinary-prime part of (3) give the necessary condition
$$
 L_0\ \ge\ p-2d+2d^2/p-
 6\left(E_0+\tfrac7{10}+\log(d(d+1)/2)
          +(2b\log T_0+1+W)/d\right).                                  \tag{6}
$$
Indeed the term $d(d-1)A_0$ costs $dA_0$ when replaced by $d^2A_0$, and $A_0\le\log 2<7/10$. For every discarded term divide by $\min(m_f,m_g)>d/6$. The complementary index bound $W\le\sum_{q\mid6n}v_q(I_p)\log q$ uses the index $I_p$ of the **full residual** order. The map to the product of the orders of the two blocks has index $|\operatorname{Res}(f,g)|$.

The following are possible orders, computed before selecting any global factor. They use the [complete index certificates](line-index.md) to enumerate the ordinary primes, then lift the critical roots and test the square class at even depth.

| $p$ | Ordinary index primes | Possible orders $\mathcal M$ | $L_0$ |
|---:|---|---|---:|
| 347 | 1039 | 173, 346 | 344 |
| 1009 | 17, 71, 337 | 9, 36, 144, 504 | 210 |
| 1051 | 701 | none | 0 |

At 1009 and 1051, (6) with the smaller of the two bounds on $W$ excludes every multiple of six from 6 through $\deg R/2$. The index at primes dividing $6n$ is respectively $2^{924}3^{24}7^{90}$ and $2^{36}5^6 7^6$. Thus the computation recovers irreducibility at both exponents without a modular factor-degree sieve. These exponents already have independent certificates. At 347 one ordinary prime allows orders containing 344 of the 346 roots of unity. A universal upper bound of one half on the raw possible-order count already fails at this exponent. A proof based on eventual sparsity would need a bound on the exceptional exponents or a finer constraint on which local splits one rational factor can realize simultaneously.

## A restriction on the size of the local contributions

For $m\mid n$, $m\ne2$, define $B_m$ by summing $r(a/2)\log q$ over all split disks of order $m$ at $q\nmid6n$. Here $r$ is the residue degree and $a$ is the positive even valuation of the normalized critical value. These numbers depend only on $p$. For every proposed cut of smaller degree $d$, its contribution from one such disk is either zero or exactly $r(a/2)\log q$. Indeed only two roots share this residue and their difference has valuation $a/2$ over the unramified center. Thus $B_m$ bounds how much any cut can collect at order $m$.

For the same order the norm bound above also applies, choosing the block $h$ of smaller Mahler measure $m_*$. Its degree is less than $6m_*$. Dividing by $m_*>d/6$, the ordinary contribution to the normalized log resultant is therefore at most
$$
 \min\{\varphi(m)+6\log\|\Phi_m\|_1,\ 6 B_m/d\}.
$$
Together with (5) and the archimedean lower bound, this proves
$$
 \sum_{m\mid n,\ m\ne2}\min\{\varphi(m),6 B_m/d\}
    \ \ge\ p-2d+2d^2/p-O\big(E_n+\log p+n^{3/4}\log(2n)\big).           \tag{7}
$$
The error is uniform in $d$ and is $o(p)$. This imposes a size requirement even when almost every order admits some split disk. For instance, let $L'$ be the total $\varphi(m)$ for orders with $B_m\ge d\varphi(m)/24$. The sum on the left of (7) is at most $L'+(n-1-L')/4$. Consequently **at least $(1/3-o(1))p$ roots must belong to orders above this threshold**. If $d=o(p)$, at least $(1-o(1))p$ must. A bound below one third on that proportion, uniform over admissible $d$ with a fixed positive margin for large $p$, would suffice for eventual Mirimanoff irreducibility.

The [Lean proof](CriticalQuotient.lean) checks the finite inequality turning the weighted sum into the one-third bound.

At $p=347$ the ordinary index is $1039^6$ and $W=0$. Thus $\sum B_m\le6\log1039$. With the finite archimedean errors used in (6), the orderwise minimum excludes every possible degree even though the raw support contains 344 roots. These are finite tests of the criterion. The uniform upper estimate required to solve the conjecture remains open.

There is a simultaneous restriction across orders and primes. Form a bipartite graph on orders $m$ and primes $q\nmid6n$ above $Y=(pd\log p)^{1/4}/\log\log p$, joining them when an ordinary split disk of that order is separated by the cut at $q$. A vertex cover consisting of orders $U$ and primes $V$ satisfies
$$
 \sum_{m\in U}\varphi(m)
 +\left(\frac{A_0}{2c}+o(1)\right)\varphi(n)|V|
 \ \ge\ p-2d+2d^2/p-o(p),\qquad c=\log(6/5).
$$
In fact the rows in $U$ have total normalized log contribution at most $\sum_{m\in U}\varphi(m)+E_n/c$. Each column has contribution at most $(A_0/2+o(1))d\varphi(n)/m_*$ by the [individual-prime norm bound](critical-index.md#no-single-prime-can-account-for-a-rational-split). The deleted primes cost $o(p)$ in the same units. Every contributing disk appears in a covered row or column. This proves the displayed bound uniformly over covers. Since $A_0/2<c$, each column coefficient is less than $\varphi(n)$ for large $p$, and every row has $\varphi(m)\le\varphi(n)$. By the bipartite matching theorem, a cut would require at least $(p-2d+2d^2/p-o(p))/\varphi(n)$ edges with **both orders and primes pairwise distinct**. The same necessary matching exists in the computable graph of possible split disks. In particular the required matching size becomes arbitrarily large along any reducible sequence for which $(p-1)/\varphi(p-1)$ tends to infinity.

## Reproducing the calculations

Run `python critical_quotient.py` with python-flint. At ten exponents from 11 to 43 it compares all invariant factors of the two groups in (2), computes the order in each cyclotomic component independently, and checks against a bivariate resultant content. Translating $P$ by $P(2)$ or $P(3)$ preserves its derivative and produces two rational linear factors. These tests include genuine rational splits, including an order correction of five at exponent 11. For the residual discriminant at 13 the correction is sixteen. The program also compares the cyclotomic evaluation determinant with the formula for $J_n$, reconstructs the three rows above, and tests (6) and its weighted refinement with rational upper bounds for all logarithms. To rebuild the prime-index inputs run `python index_certificate.py --bound 11 --extra 347 1009 1051`.

Run `gp -fq < check_critical_discriminant.gp` for the first-valuation count on the original Fermat section. It compares (4) with polynomial discriminants at every prime exponent from 11 through 61, and with independently computed field discriminants through 43. At exponent 59 the normalized calculation includes $59^{12}$ in addition to the earlier prime-to-$6pn$ count. From the pinned environment in `../thirteen/lean` run `lake env lean ../../mirimanoff/CriticalQuotient.lean`. The global cyclotomic identities and archimedean estimates in this note remain manuscript arguments.
