# The field discriminant and two large primes required by a Fermat line factorization

Let $p\ge11$ be prime, $n=p-1$, and $b=1,2$ according as $p=5,1\bmod6$. Write
$$
 P(X)=\frac{X^p+(1-X)^p-1}{p}=X(X-1)(X^2-X+1)^b R_p(X).
$$
The residual polynomial is squarefree and monic. Put $A_p=\mathbb Q[X]/(R_p)$ and let $\mathcal O_p$ be the product of the integer rings of its field factors. The following are unconditional proof drafts.

1. At every prime $q\ge5$ with $q\nmid p-1$, cyclotomic critical values determine the exact valuations of the maximal-order discriminant and the index $[\mathcal O_p:\mathbb Z[X]/(R_p)]$. This includes $q=p$. A residue square test determines the complete list of local factor degrees.
2. If the monic Mirimanoff invariant $T_p$ splits over $\mathbb Z$ as $GH$, put $k=\min(\deg G,\deg H)>0$. For every sufficiently large $p$, there must be **at least two distinct primes** $q\nmid p-1$ dividing $\operatorname{Res}(G,H)$ with
$$
                   q\gg (pk\log p)^{1/4}\gg p^{1/3}(\log p)^{1/12}.
$$
At least one is different from $p$. More generally there are at least $(1-o(1))p/\varphi(p-1)$ distinct such divisors above $(pk\log p)^{1/4}/\log\log p$. The second bound counts primes above this latter threshold. These necessary conditions do not determine whether any factorization exists.

The [Newton polygon calculation](order-primes.md) gives the corresponding factor and index formulas at every prime dividing $6(p-1)$, including the wild layers at two and three. Together the two calculations describe all finite primes.

## A local formula including the exponent prime

Fix an embedding of the $n$th roots of unity into an unramified extension of $\mathbb Q_q$; normalize $v(q)=1$. In the residue field take all pairs $z,t\in\mu_n$ with $t=1+z$. Let $\zeta,\eta$ be their unique $n$th-root lifts. Omit pairs with $1+\zeta=\eta$ exactly. For each remaining pair define
$$
 s=v(1+\zeta-\eta),\qquad w=(1+\zeta)^n,\qquad a=s-\mathbf1_{q=p}.
$$
Factorization of $w-1$ over $\mu_n$ gives $v(w-1)=s$. Sum over geometric pairs, including all Frobenius conjugates separately. Then
$$
 v_q(\operatorname{disc}R_p)=\sum a,\qquad
 v_q(|\operatorname{Disc}\mathcal O_p|)=\sum(a\bmod2),\qquad
 v_q([\mathcal O_p:\mathbb Z[X]/(R_p)])=\sum\lfloor a/2\rfloor.       \tag{1}
$$

Indeed $P'=X^n-(1-X)^n$. Its finite roots are $c=\zeta/(1+\zeta)$ for $\zeta\ne-1$, distinct modulo $q$ wherever $1+\zeta$ is a unit. The remaining possibility of a nonunit denominator cannot occur, since $q\nmid n$ and $-1\in\mu_n$. At $c$ one has
$$
 P(c)=(w^{-1}-1)/p,\qquad P''(c)=n(1+\zeta)^2/(\zeta w).
$$
The second derivative is a unit. For $q\ne p$, a multiple root of the reduction of $P$ must have $w\equiv1$. For $q=p$ this congruence holds automatically at all finite critical centers, and multiplicity two requires $v(w-1)>1$. The linear cusp factors are simple and separate at these primes. If $p=1\bmod6$, the two exact critical zeros are precisely the double roots in the removed quadratic; their second derivatives are units. If $p=5\bmod6$, the quadratic roots have unit derivative since their critical ratios have order three, which does not divide $n$, and $q\ne3$. Thus all multiple roots remaining in $R_p$ have multiplicity exactly two and occur at the centers with $a>0$.

In the unramified ring of a center, put $T=X-c$. The local equation for $P$ is $P(c)+T^2u(T)$ with $u(0)=P''(c)/2$ a unit. An integral invertible change $Z=T\sqrt{u(T)/u(0)}$ gives the two roots as $Z^2=-2P(c)/P''(c)$. It preserves valuations of differences inside this disk since its linear coefficient is one. The square class of the right side is that of $2\zeta(w-1)/(pn)$. Write $f$ for the degree of the Frobenius orbit of the center. Its reduction generates $\mathbb F_{q^f}$ since $z$ and $c\bmod q$ are related by an invertible fractional linear transformation; thus the point field locally contains the unramified base of degree $f$. The two roots have difference of valuation $a/2$, and roots in distinct disks have unit difference.

For odd $a$ this orbit gives one ramified factor of degree $2f$ and tame discriminant exponent $f$. For positive even $a$ it gives two factors of degree $f$ if the unit $2\zeta(w-1)/(pnq^a)$ is square in $\mathbb F_{q^f}$, and one unramified factor of degree $2f$ otherwise. Simple residue factors lift unramified with their degrees. Adding the different exponents and the squared-difference valuations proves the first two identities. The order-index identity proves the third. In particular a monic rational factorization $R_p=gh$ can have roots of $g,h$ in the same residue disk **only in the split, even case**, and its contribution to $v_q(\operatorname{Res}(g,h))$ is then $fa/2$ per separated Frobenius orbit. This also handles coincidences of branch values at different centers. [Local differents](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf)

The [exact local calculator](critical_index.py) uses the nonsingular Newton iteration for $\zeta^n=1$ in an unramified residue algebra. It compares all local factor degrees with PARI's $q$-adic factorization and the exponent in (1) with its independently computed maximal-order discriminants. At $(p,q)=(59,59)$ the valuations of polynomial discriminant, field discriminant and index are $(12,12,0)$. At $(233,59)$ they are $(75,51,12)$. There are six split even-depth disks and six inert even-depth disks of degree one in the latter example; only the former six can separate rational factors.

## Bounding all deep torsion pairs at one auxiliary prime

At fixed $q\ge5$, consider **all** prime-to-$q$ roots $\zeta,\eta$ of unity with $s=v(1+\zeta-\eta)>1$ finite, with no exponent restriction. Each has a distinct first residue coordinate $z$ because the prime-to-$q$ roots of unity reduce bijectively to the nonzero residue elements and $\bar\eta=1+z$. Put
$$
 U_q(X)=\frac{(1+X)^q-X^q-1}{q X(X+1)(X^2+X+1)^b},\qquad
 b=\begin{cases}1&q=5\bmod6,\\2&q=1\bmod6.\end{cases}
$$
This is $R_q(-X)$, with $U_5=U_7=1$. Put $L_q=|\operatorname{Res}(U_q(X),U_q(X^q))|$ (one for a constant). We have the aggregate, computable bound
$$
                    \sum (s-1)\le v_q(L_q),\qquad \log L_q\ll q^3.        \tag{2}
$$

For the proof, unramified Frobenius $\sigma$ sends both lifts to their $q$th powers. Writing $\delta=1+\zeta-\eta$, the expression $(\eta+\delta)^q-(\eta^q+\sigma\delta)$ has valuation exactly $s$ because all terms except $-\sigma\delta$ have valuation greater than $s$. Removing the standard factors costs zero valuation; if $z$ is a primitive cube root then both lifts are exact, and $z=0,-1$ is impossible. Therefore $v(U_q(\zeta))=s-1$, and applying Frobenius gives the same value at $\zeta^q$. In particular all such $z$ are roots of $U_q\bmod q$. Extend their lifts to enough nodes with distinct residues over a finite unramified extension. Evaluating the columns of the Sylvester matrix at these nodes multiplies its determinant by a unit Vandermonde determinant. The row for $\zeta$ is divisible by $q^{s-1}$. This proves the sum bound, with each Frobenius conjugate counted once. [Weighted resultant lemma in Lean](CriticalFactors.lean)

Beukers's coprimality theorem gives $L_q\ne0$. A common zero $u$ would satisfy both $(1+u)^q=1+u^q$ and $(1+u^q)^q=1+u^{q^2}$. Therefore it would be a nonstandard common zero at indices $q,q^2$. For the size bound, $D=\deg U_q<q$, $m(U_q)=O(q)$ since it is a monic factor of a polynomial of coefficient sum at most $2^{q+1}$, and $\log\|U_q\|_1\le D\log2+m(U_q)$. Multiplying $|U_q(\alpha^q)|\le\|U_q\|_1\max(1,|\alpha|)^{qD}$ over the roots of the monic polynomial gives (2). Tate and Voloch's bound on the *number* of deep pairs gives related context; here the resultant bounds their *total excess valuation*. [Beukers](https://www.sciencedirect.com/science/article/pii/S0022404997000066) · [Voloch](https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/torgm.pdf)

By (1) every separated pair has $a/2\le s-1$. Thus (2) bounds the entire $q$ contribution to a cut by $O(q^3)$ in logarithmic units, independently of $p$, when $q\nmid n$. It also gives $v_q(W_n^*)\log q\ll n\log q+q^3$ for the regularized Wendt product: at the prime-to-$q$ level add the at most $n$ first digits; the [prime-power increments](wendt-valuations.md) cost $O(n)$ in valuation. Exact pairs contribute only unit factors at the prime-to-$q$ level after their zero factors are removed.

## A finite certificate for all torsion orders at primes below 2000

For every prime $5\le q<2000$ and every pair of roots of unity $\zeta,\eta$ with $1+\zeta\ne\eta$, one has $v_q(1+\zeta-\eta)\le2$ **except** at six ordered pairs at each of $q=1063,1721$. All twelve exceptions have valuation exactly three. The valuations are for a fixed embedding into $\overline{\mathbb Q}_q$. At each exceptional prime the pairs form two Frobenius orbits of degree three.

Here is a finite test covering all orders. Write
$$
 V_q(X)=\frac{U_q(X^q)\bmod U_q(X)}{q}
$$
with monic polynomial remainder in the numerator. It is integral by Frobenius reduction. If a prime-to-$q$ pair has finite depth at least three, the equal valuations of $U_q(\zeta),U_q(\zeta^q)$ shown above imply $U_q(z)=V_q(z)=0$ in the residue field. The [certificate](torsion_depth.py) computes the remainder modulo $q^2$ and the gcd modulo $q$. Among the 301 primes tested, 299 gcds are constant. At 1063 the gcd is the product of the two cubics
$$
 X^3+412X^2+409X-1,\quad X^3+654X^2+651X-1,
$$
and at 1721 the corresponding coefficient pairs are $(684,681)$ and $(1040,1037)$. The script lifts $z$ and $1+z$ to their roots of unity modulo $q^4$ in the unramified cubic ring, verifying that the difference vanishes modulo $q^3$ and is nonzero modulo $q^4$. At 1063 the least common multiple of the two orders is 2,262,066 in both orbits. At 1721 it is 5,927,126.

For arbitrary torsion orders containing a $q$-power, strip off the prime-to-$q$ parts and use the [prime-power expansion](wendt-valuations.md). If the maximum $q$-power order is $q^j>1$, the first or second coefficient in a primitive $q^j$-root minus one is a unit whenever the reduction vanishes. Thus the valuation is at most $2/\varphi(q^j)<1$ for $q\ge5$. This proves coverage of all torsion orders. For $11\le q<2000$ the bound two is attained away from the exceptions: a nonstandard root of $U_q\bmod q$ gives $s\ge2$ by the exact Frobenius valuation above applied also at $s=1$. None of $0,-1$ or the primitive cube roots is a root of the residual polynomial modulo $q$ as follows from the derivative and standard-factor calculations for $p=q$.

In particular for **every** prime exponent $11\le p<2000$, the residual polynomial order is maximal at $p$. Indeed when $q=p$ all the residue centers are in $\mathbb F_p$, whereas the exceptional pairs just found have degree three. Thus $s\le2$ and $a\le1$ at these centers in (1). The same calculation gives a contrasting infinite family. If $p\equiv1\pmod{2262066}$ and $1063\nmid p(p-1)$, the two exceptional cubic orbits each give a degree-six local field with ramification index two at 1063 and contribute three both to the discriminant exponent and to the index exponent. For instance $p=2262067$ is prime. At 1721 the corresponding progression is $p\equiv1\pmod{5927126}$ with $1721\nmid p(p-1)$, including the prime $35562757$. These statements are local and require no factorization of either large global polynomial.

## No single prime can account for a rational split

Use the [invariant, archimedean determinant and resultant inequalities](factor-resultant.md). Write $g,h$ for the two factors upstairs, with $d=\deg g=6k\le\deg R_p/2$. Then $|\operatorname{Res}(g,h)|=|\operatorname{Res}(G,H)|^6$. Put $A=m(1+X-Y)>0$. The prior derivative and determinant estimates give, uniformly over cuts,
$$
                  \log|\operatorname{Res}(g,h)|\ge (A/2-o(1))pd.        \tag{3}
$$
Indeed (3) of the earlier note, retaining its original $A$ in the $(d-1)A$ term, gives coefficient $(1-2d/p)\log(6/5)+(d/p)A$ before errors $o(1)$. Jensen on the positive cosine arc gives $A\le(2/3)\log(3\sqrt3/\pi)<2\log(6/5)$, since $\pi>25/8$ and $\sqrt3<7/4$. Take the minimum for $0\le d/p\le1/2$.

For **each** $q\ge5$, $q\nmid n$, the complementary upper bound is
$$
          v_q(\operatorname{Res}(g,h))\log q\le (A/2+o(1))\varphi(n)d.   \tag{4}
$$
Here the error is uniform even when the prime $q$ varies. There are at most $d$ separated geometric centers because each uses a distinct root of $g$. At each of them the contribution is at most $(s/2)\log q$. For $K=\mathbb Q(\zeta,\eta)\subseteq\mathbb Q(\mu_n)$ the algebraic integer $1+\zeta-\eta$ is nonzero and
$$
 s\log q\le\log |N_{K/\mathbb Q}(1+\zeta-\eta)|.
$$
We show that for any fixed $\epsilon>0$, all but $O_\epsilon(1)$ centers have right side at most $\varphi(n)(A+\epsilon)$. The bound is always $\varphi(n)\log3$.

On the complex unit torus truncate $\log|1+X-Y|$ from below at $-T$ and choose $T$ so that its Haar integral is within $\epsilon/3$ of $A$ (integrability follows also from Jensen). Majorize the resulting continuous function uniformly within $\epsilon/3$ by a real trigonometric polynomial. For each nonconstant character $X^iY^j$ in it, its Galois average at $(\zeta,\eta)$ is the Ramanujan mean $\mu(M)/\varphi(M)$ for $M=\operatorname{ord}(\zeta^i\eta^j)$. Its modulus tends to zero with $M$. For any fixed $M_0$, only $O_{i,j,M_0}(1)$ of the centers can have $M\le M_0$: in the residue field they satisfy $z^i(1+z)^j=\omega$ for a root of unity of order at most $M_0$. This rational function is nonconstant in every characteristic, by its orders at $0,-1$. The number of its roots for any $\omega$ is bounded in terms of $i,j$ alone. Thus all nonconstant terms of the majorant average to less than $\epsilon/3$ in total off a bounded list, uniformly in $p,q$. This proves the norm estimate. Finally $d\to\infty$ uniformly as $p\to\infty$ by the [integral-point degree bound](fermat-line.pdf). This absorbs the exceptional list and proves (4).

Primes over $6n$ contribute $O(p\log p)$ in total by the [Wendt bounds](wendt-valuations.md) and $\operatorname{Res}(g,h)^2\mid\operatorname{disc}R_p\mid W_n^*$ in absolute value; if $3\nmid n$ use the separate fixed-prime bound at three. The remaining primes up to $Y$ contribute $O(Y^4/\log(2Y))$ by (2) and the elementary Chebyshev bound. Since $\varphi(n)\le n/2$, even after deleting **any one** additional prime, (3) and (4) leave a positive absolute multiple of $pd$ outside $6n$ and above $Y=c(pk\log p)^{1/4}$ for small fixed $c>0$. This proves the two-prime assertion. At $Y=(pk\log p)^{1/4}/\log\log p$ the small-prime error is $o(pd)$. Divide the remaining mass in (3) by the individual cap (4) to get the asserted number of primes. Finally $k\gg(p/\log^2 p)^{1/3}$ by the degree bound. All estimates are for hypothetical cuts. The proof gives no factor of $R_p$.

## A sufficient bound for unconditional irreducibility

There is a more selective quantity to bound than the full discriminant or index. Define $S(p)$ by summing only over the split even-depth Frobenius orbits at primes $q\nmid6(p-1)$:
$$
 S(p)=\sum_{q}\log q\sum_{\text{split orbits at }q} f\,a/2 .
$$
This is finite by (1), and excludes every ramified or inert orbit regardless of its depth. For a rational cut with smaller degree $d=6k$ upstairs, its log resultant is at most $S(p)+O(p\log p)$, by the exact separated-disk calculation and the bound at primes dividing $6(p-1)$. The lower bound (3) and $d\gg (p/\log^2 p)^{1/3}$ therefore give the implication
$$
       S(p)=o\!\left(p^{4/3}/(\log p)^{2/3}\right)
       \quad\Longrightarrow\quad R_p\ \text{is eventually irreducible}.
$$
The implication also holds along any unbounded sequence of prime exponents on which the displayed bound holds. At a given cut one can tighten its upper bound by summing only the largest $d$ geometric contributions at each prime, since each separated geometric center uses a distinct root of the smaller factor. A bound on $S(p)$ of the indicated size is open here. This supplies a quantitative target for attempts to remove the uniform height hypothesis from the line theorem; an independent argument is still required away from the line.

## Reproduction

Run `python critical_index.py --gp gp` and `python torsion_depth.py 1999` with python-flint and PARI/GP. From the pinned environment in `../thirteen/lean`, run `lake env lean ../../mirimanoff/CriticalFactors.lean` and `lake env lean ../../conic-exclusion/CriticalResidues.lean`. The latter checks uniqueness of two-coordinate lifts with invertible Jacobian in any local ring.
