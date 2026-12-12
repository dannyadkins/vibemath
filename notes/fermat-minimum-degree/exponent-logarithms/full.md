# The derivative matrix through the full range by coordinate symbols

**Research draft, requiring independent review.** Let $p\ge11$ be a regular prime, $P=p-1=2g$. Consider a rational effective divisor of degree at most $p-2$ on $x^p+y^p=1$ away from the coordinate cusps in characteristic zero. Form the moments $A_j$ of [the noncuspidal reductions](moments.md#the-moments). As in [the earlier argument](../cyclotomic-reduction/exponent-orbits.md), the reductions lie on the line, satisfy $\ell(y)=0$ away from the cusps, and have permutation symmetry there.

The proposed result is that [equation (48)](moments.md#the-matrix-in-the-moment-coordinates) is necessary at **every even $6\le n\le p-3$**. We use [the pair comparison (56)](pairs.md#localization-without-a-bound-on-the-common-ramification-index). This proof does not use the size of the wild sample set, interpolation of the Galois action, or a divisibility bound on the quotient Jacobians. The constants agree with [those of (37)](derivative.md#statement) wherever the earlier exterior representations exist. None of this proves the required rank at general primes.

Fix $m=p+1-n$, so $4\le m\le P-4$, and use the notation and hypotheses of [the pair construction](pairs.md). In particular the valuation on $F$ has $v(\pi)=1$, and the branch of the logarithm has $\log p=0$. Below $q_s$ denotes a log coefficient, distinct from a rational prime.

## The arithmetic functional

Let $\widehat W$ be the exact $\mathbb Q_p$-valued bilinear expression of [the fourth descent](ninth.md#a-comparison-on-the-real-local-field) in the even coefficients and valuations, now defined on all of $F^\times$. Namely, with $l_i$ denoting the exact coefficient at $\pi^i$,
$$
 \widehat W(f,g)=\frac{v(g)l_m(f)-v(f)l_m(g)}m+
       \sum_{\substack{r+s=m\\r,s>0\ {\rm even}}}
                   \frac{s-r}{2m}l_r(f)l_s(g).
$$
On real elements it reduces to $W_m$ of [equation (51)](pairs.md#an-exterior-form-over-a-tame-local-field). Indeed one may take lifts in $T^2$, so through index $m+P<2p$ there is no log denominator divisible by $p$ in positive even degree. At $m+2P$ the loss is at most one. This also verifies the assertion in the presence of nonzero valuations.

For $V$ a wedge combination of global real $p$-units choose $\partial A+p\Gamma=V$ over $K$ with $\Gamma$ of trivial tame symbol away from $p$. Such a choice exists. The class of $V$ in $K_2(K)/p$ vanishes by the norm-residue theorem and [Brauer reciprocity](https://pagine.dm.unipi.it/tamas/CFT.pdf#page=8). Indeed after identifying the twist using $\zeta$, the Brauer class is zero at every place except possibly the unique place above $p$. At a finite place of residue characteristic other than $p$ the two unit classes are unramified and their cup product vanishes. Use the correction by $\zeta\wedge a$ in (54) to arrange the tame symbols of $\Gamma$. Define
$$
       \mathcal R_m(V)=\frac{[m]\mathcal D(A)-\widehat W(V)}p
                              +W_m(\Gamma)\pmod p.                           \tag{57}
$$
It is well defined by the proof of (55) applied to the difference of two choices and by (53). It is integral since $[m]\mathcal D(A)\equiv W_m(\partial A)\bmod p$ and $W_m$ on $F$ is integral. The latter follows from (51) for $e=1$. It depends only on $V$ modulo $p$ in the exterior square of real $p$-units, by the agreement of the two exterior forms there. Given a symbol representation in real $p$-units modulo $p$, one can take $\Gamma$ in the exterior square of those $p$-units, so (57) is exactly the earlier regulator of that representation.

For $i+j=n$ odd indices at least three use $a=i-1$, $b=j-1$, $r=P-a=p-i$, $s=P-b=p-j$. Then $r+s=m+P$. With $V_a,V_b$ the normalized real unit classes of [the derivative calculation](derivative.md#the-jacobi-sum-action), use
$$
                   C(a,b)=m/2-r+m\mathcal R_m(V_a\wedge V_b).
$$

## Normalizing a cusp

Permute the original coordinates to make the number $c$ of reductions with $y=1$ the least of the three cusp multiplicities. This is harmless by permutation symmetry off the cusps. In this cluster $v(x_i)\ge P/c>3$ when it is nonempty. Since the ramification index is smaller than $P$, $v(1-y_i)>1$ and the product identity for $1-y_i^p$ gives
$$
                   v(1-y_i)=p v(x_i)-P>2P+2.
$$
Write $X_0$ for the local product of the $x_i$ of this cluster, with empty product one. Set
$$
 Q_a=\prod_i(1-\zeta^a y_i),\qquad
 Q'_a=Q_a/c_a^c\ (a\ne0),\qquad Q'_0=p^c Q_0,\qquad
 R'_{bh}=Q'_{b+h}/Q'_b .
$$
Here and below $c_h=1-\zeta^h$ as in (56). We have $\prod_a Q'_a=(\prod_i x_i)^p$. For a single point of this cluster take the global reference
$$
 S_b^0=\sum_{h\ne0,-b}[c_h/c_{-b}],\qquad w_b^0=c_{-b}\wedge c_b.
$$
Its boundary is $U_b^0+p w_b^0$, where $U_b^0=\sum_{h\ne0}c_h\wedge R^0_{bh}$ and $R^0_{bh}$ equals $c_{b+h}/c_b$ for $h\ne-b$ and $1/(p c_b)$ for $h=-b$. Indeed the product of the $p-2$ ratios for $h\ne0,-b$ is $p/c_b^P$. Subtract $c$ copies of these references with the weights $\lambda_b$ from $S,w,U$, obtaining $S',w',U'$ with $R$ replaced by $R'$. In (54) one subtracts the corresponding symbols from $A$ and **adds** the corresponding $w_b^0$ to $\Gamma$. Formula (56) is unchanged in the primed notation, and the tame-symbol prescriptions still hold.


After subtraction of the reference the $y=1$ cluster has negligible contribution to $[m]\mathcal D(S')/p$. Indeed $z_{ib}/(1/c_{-b})$ differs from one in valuation greater than $2P+1$. For $h\ne-b$ the arguments and complements at the center are units. On that disk the differential of $\mathcal D$ has integral constant term and higher terms have at most the logarithmic denominator loss before integration. More explicitly at an increment of valuation $H>2P+1$ the term at degree $l\ge1$ has valuation at least $lH-2P\lfloor\log_p l\rfloor>2P$. At $h=-b$ reflect to the small complement and use the series directly. The extra logarithm of that complement is integral since its factors are powers of $x_i$, $p$, $c_b$ and units close to one. Here $x_i$ belongs to a tame point field with ramification less than $P$, so its log is integral. Thus all these errors are harmless even after division by $p$.

In $W_{m,L_j}$ one can likewise use $z_{ib}=1/c_{-b}$ and $u_{ib}=x_i/c_b$ on this cluster. A unit differing from one in valuation greater than $2P+1$ admits a lift with first positive index greater than $2e_jP$. Its log does not affect (51) at $l=0,1$. At $l=2$ the other log has at most one denominator factor $p$ in the remaining range of indices below $e_j m<p^2$. Hence the remaining contribution of the cluster to $W(w')$ is that of $-\sum_b\lambda_b c_{-b}\wedge X_0$. By compatibility and $X_0\in\mathbb Q_p$ this equals
$$
                     -v(X_0)\,l_m(c_1)/m\pmod p .                            \tag{58}
$$
In (51) the constant log of $X_0$ vanishes modulo $p$. Also $v(R'_{bh})=0$ except at $h=-b$, where it is $p v(X_0)$. Consequently (58) cancels the valuation part from the second entries in $\widehat W(U')/p$ when the two terms are added.

## Right side of the comparison

Write $R'_{bh}=V_{bh}\gamma_{bh}^p$ with $V_{bh}$ a global $p$-unit. This is possible by regularity. In fact, after removing the prime above $p$ the fractional ideal is a $p$th power and every ideal with principal $p$th power is principal. Choose $V_{bh}$ as a real $p$-unit times a power of $\zeta$, allowing prime-to-$p$ denominators in the multiplicative group. For $p$-units this uses the quotient by conjugation and the single place at $p$.

Put $V=\sum\lambda_b c_h\wedge V_{bh}$. It is a combination of $p$-unit wedges, and the tame prescription for $U'$ comes from $\sum\lambda_b c_h\wedge\gamma_{bh}$. Formula (57) extends to these wedges in the following precise sense. Define the same expression on arbitrary global $p$-unit wedges using trivial tame symbols. The argument for existence and choice independence still works. It vanishes on wedges with a factor $\zeta$ in the present character when the other factor is a $p$-unit. Indeed (53), the definition of $\widehat W$ and the intrinsic transformation of $\mathcal D$ give character $m$. The only odd part of a $p$-unit class is the $\zeta$ line, and its wedge with itself is zero. More explicitly for a torsion wedge the value has exponent $p$, so the assertion follows by applying complex conjugation to the wedge with the real part. On real $p$-units the functional already factors modulo $p$. Denote the resulting value on $V$ by $\mathcal R_m(V)$.

The difference between $W_m(c_h,\gamma)$ and $\widehat W(c_h,\gamma)$ modulo $p$ comes only from the factor $\zeta^{h/2}$ of $c_h$ modulo real elements and signs. Indeed the real part pairs only with the real part in even character. Directly,
$$
                 W_m(\zeta,\gamma)=-l_{m-1}(\gamma)/m\pmod p.
$$
Use a formal lift of $\zeta$ whose log through degree $P-1$ is $T$ modulo $p$. Its log at index $p$ has coefficient $1/p$ up to integral terms. In (51) the coefficient multiplying the log of $\gamma$ at $m-1$ is $(m-2)/(2m)-1/2$. The possible pole from the other log at $p$ is multiplied by the zero coefficient at $m-1$ of the first formal log modulo $p$. These are the only surviving terms.

For the sum over $h$ the discrepancy is zero. In fact $l_{m-1}(Q'_1)$ is divisible by $p$, since $R'_{b,-b}=Q'_0/Q'_b$ is a $p$-unit times a $p$th power, $Q'_0$ is rational and the odd index is greater than one. For fixed $b$, therefore,
$$
 l_{m-1}(\gamma_{bh})\equiv
         ((b+h)^{m-1}-b^{m-1})\,l_{m-1}(Q'_1)/p\pmod p.
$$
Its sum with weights $h$ is zero by the power sums since $m<P$. It follows that (56) in the primed notation becomes
$$
 \frac{[m]\mathcal D(S')-\widehat W(U')}{p}
                -\sum_j W_{m,L_j}(w'_j)=\mathcal R_m(V)\pmod p.              \tag{59}
$$
Here the choice of the $\lambda_b$ affects neither the identity nor the calculations below.

## The dilogarithm at the other points

Keep $b$ fixed for the moment. On the remaining clusters $z=z_{ib}$ is integral. Write $u=u_{ib}$. Using $\sum_h\log(1-c_h z)=p\log u$ gives
$$
 \frac1p\sum_{h\ne0}\mathcal D(c_h z)
  =\sum_{l\ge1} \frac{a_l z^l}{l^2}
      +\tfrac12\log z\log u
      +\frac1{2p}\sum_{h\ne0}\log c_h\log(1-c_h z),
 \qquad
 a_l=\sum_{a=0}^{\lfloor l/p\rfloor}(-1)^a\binom l{pa}.                       \tag{60}
$$
This is the binomial sum over the $p$th roots of unity. The first series reduces to $L_2(z)$ modulo $p$. Indeed $a_l=1$ for $l<p$, $a_p=0$ and $v_p(a_l)\ge\lceil l/P\rceil-1$ by the valuation of $c_h$. The only additional index to check is $2p$. Here $a_{2p}=2-\binom{2p}p$ is divisible by $p^3$, by expanding $2\prod_{i=1}^{p-1}(1+p/i)$ and using $\sum i^{-2}=0\bmod p$ and $\sum1/i=0\bmod p^2$ by pairing opposite indices. For multiples $lp$ with $l\ge3$ the valuation bound is at least $l>2+2v_p(l)$.

After summation the last term in (60) may use $\log R'_{bh}$ in place of the sum of the logs. The missing $y=1$ ratios after dividing by $R^0_{bh}$ differ from one in valuation greater than $2P$ for $h\ne-b$. At $h=-b$ their product is $X_0^p$ times a unit this close to one, since $(1-y_i^p)/(p(1-y_i))$ differs from one in valuation at least $v(1-y_i)$ for this cluster. The log of $X_0^p$ is in $p^2\mathbb Z_p$.


## Why the lifted points can be replaced by residues

We explain the reduction of the other terms, including possible collisions. In a local orbit of ramification $r<P$ use $T$ for the formal lift of $\varpi$ in (51) and put $\rho=T^{E/r}$, $E=eP$. Use the choices made in [localizing (56)](pairs.md#localization-without-a-bound-on-the-common-ramification-index). For a fixed residue embedding the point coordinates are Laurent series in $\rho$ over unramified integers, and their conjugates over the unramified field substitute $\xi\rho$ for $\rho$ with $\xi^r=1$. Indeed after unramified extension the field is generated by a root of $-p$ of degree $r$, which we may take to be $\varpi^{E/r}$. Use a lift of $\zeta$ in $T^e$. The expressions $z,u$ at the points under consideration are units of these series after removing any powers of $\rho$. At $y$ reducing to infinity divide numerator and denominator first by $y$. At $y$ reducing to zero keep the power of $\rho$ in $z$ as a valuation. At every point all nonconstant terms of the unit series start in degree at least $e$.

For $L_2(z)$ the coefficient at $k=em$ modulo $p$ after the sum over conjugates uses only degree zero in $\rho$, since any other surviving degree is at least $E$ in $T$. For $\tfrac12\log z\log u$ and $W_{m,L}(z,u)$, this argument applies directly at $k$ as the log coefficients there and below are integral. Recall $\log\varpi=0$. In the latter expression keep the integer valuations in (51). For precision at $k+lE$ we record the details.

* For $l=1$, both the outer index and its counterpart at $l=2$ are prime to $p$. Through degree $k+2E<3pe$ a log expanded in nonconstant terms starting at degree $e$ has denominator loss at most one. For $l=2$ the only way for two such losses to occur simultaneously is for both indices to be divisible by $p$, impossible since their sum is prime to $p$. The tails for $l\ge3$ vanish by the proof of (51).
* At $l=1$ a lost denominator in a log coefficient is detected by multiplying by $p$ and reducing. The result is supported on $p$th powers of monomials. This follows by expanding the log of the unit divided by its constant term. A surviving positive power of $\rho$ from such a monomial already has exponent at least $p$ in $\rho$. When coupled with other factors, the sum over conjugates requires that exponent to become a multiple of $r$. Since $p>r$, the next such multiple is at least $2r$ and therefore exceeds the available degree $k+E<2E$ in $T$. If the pole comes from a term independent of $\rho$, it requires degree at least $pe$ in $T$, leaving less than $E$ for the other factor. The latter can again contribute only its constant part in $\rho$. This argument applies to the product terms in both expressions. A valuation term in (51) has no lost denominator at $k+E$.

Thus it suffices to use the degree-zero parts in $\rho$ of the units, with multiplicities, retaining the valuations. At $y$ reducing to zero we have $u$ reducing in this substitution to a constant with residue one. Its positive log coefficients vanish and its constant log is in $p\mathcal O_0$. At $y$ reducing to infinity the substituted $z$ is one and has valuation zero. These clusters have zero contribution to the first two terms of (60) minus $W_{m,L}(z,u)$ at the required coefficient.

## The remaining local coefficient

By scaling $\pi$ take $b=1$ in the noncuspidal calculation. We will multiply its result by $b^m$ at general $b$, and the sum against $\lambda_b$ retains it. Use $y$ now for a noncuspidal residue and work through degree $m$ in the variable $h$ corresponding to $\pi$. Set
$$
 Y=y e^h,\quad Z=Y/(Y-1),\quad z_0=y/(y-1),\qquad
 F(h)=\log\big((1-Y)/(1-y)\big),\quad F_i=[h^i]F.
$$
The formal lift of $\zeta$ is $e^h$ modulo $p$ through degree $P-1$ as in the proof of (38). The coefficient of $\tfrac12\log z\log u$ after evaluation at $\pi$ and reduction is
$$
             [h^m]\tfrac12 F(h)^2-z_0^p F_{m-1}.
$$
Indeed the evaluated positive log coefficients of the two units agree since their ratio is a root of unity times an unramified constant. Those of $u$ are $-F_i$ except at one, where the term of formal degree $p$ adds $F_1^p=z_0^p$, using $\pi^P=-p$. The same computation as for $W_m(\zeta,\gamma)$ above gives $W_m(z,u)=F_{m-1}/m$ modulo $p$, since the unramified unit factor of $z/u$ has constant log divisible by $p$. These calculations commute with the unramified sum, and require no choice of the residues in the prime field.

The identities $F'=Z$ and $\ell(y)=0$ give
$$
 \ell(Y)=(1-y^p)(h-F)-h,\qquad
 \ell(Z)=F-z_0^p h,\qquad
 \frac{d}{dh}L_2(Z)=(1-F')(F-z_0^p h).
$$
The first follows by differentiating $\ell(Y)$, and the second by inversion and reflection. Use truncated identities through degree $m$, differentiating through degree $m-1$. Since $m\ge4$, it follows that
$$
 [h^m](L_2(Z)+F^2/2)-z_0^p F_{m-1}
                 = (1-z_0^p) F_{m-1}/m.
$$
Summing $F_{m-1}$ by itself over the residues gives zero by inversion, since it is the odd positive coefficient of index $m-1>1$ in the log of a reciprocal polynomial at $e^h$. Thus the total $W_m(z,u)$ for these points is zero. By the same geometric series as in (46),
$$
         F_{m-1}=-\frac{L_n(y)}{(m-1)!(1-y)^p},\qquad 1-z_0^p=(1-y)^{-p}.
$$
Consequently the total from the first two terms in (60) minus the exterior form on the point coordinates, apart from (58), is
$$
        -\frac1{m!}\sum_y\frac{m_y L_n(y)}{(1-y)^{2p}}
                      =-\frac{J}{m!\,n},                                    \tag{61}
$$
where $J$ is the triangular sum of [the moment calculation](moments.md#eliminating-the-squared-denominators).


## A Jacobi sum for the mixed logarithms

Write $q_s=l_s(Q'_1)\bmod p$ and $a_r=l_r(c_1)\bmod p$ for positive even $r,s<P$. Then
$$
             q_s=-A_{p-s}/s!,\qquad a_r=B_r/(r\,r!).
$$
For the first assertion, apply (46) to the noncuspidal factors. The same conjugate sum as above allows reduction to their residues, now for a single log at an even positive index. The factors at zero and infinity give zero, removing $-\zeta y_i$ first at infinity. The factors at one have been normalized to be close to one. For the second assertion take the real unit ratio of (38), whose log coefficient is $2(a^r-1)a_r$ at $r$ for the ratio of the squared absolute values at $a$ and one. Also $l_0(c_1)=0$ since $\prod_h c_h=p$.

For even $r,s$ in this range with $r+s\equiv m\bmod P$, put
$$
              K(r,s)=\sum_{h\ne0}\omega(h)^r\omega(1+h)^s
$$
with $\omega(0)=0$. The coefficient from the two positive characters in the sum over $h$ is this Jacobi sum, since $\sum_h\omega(h)^r=0$. Scaling by $b$ and summing with $\lambda_b$ contributes a common factor $\sum_b\lambda_b\omega(b)^m\equiv1\bmod p$. The needed evaluations are
$$
 \begin{array}{ll}
 K(r,s)/p=-1/\binom mr\bmod p & (r+s=m),\\
 K(r,s)=-\binom{s}{P-r}\bmod p & (r+s=m+P).
 \end{array}
$$
The second follows by the power sums. For the first use $K(r,s)K(P-r,P-s)=p$, then apply the second formula to the latter sum. For completeness the product identity follows by writing a Jacobi sum of two characters as the product of their Gauss sums divided by the Gauss sum of their product. Group the two summation variables by their sum, with zero contributing nothing since the product character is nontrivial. A Gauss sum times that of the inverse character gives $p$ times the character at $-1$ by additive orthogonality, and the signs cancel. Replacing $h$ by $-h$ does not change the sums here.

In (59) combine the last term of (60) with $-\widehat W(U')/p$. The constant coefficient of the second log contributes zero, since only $h=-b$ can give a nonzero constant and then the difference of constant logs is
$$
             \log Q'_0-l_0(Q'_1)
                =p\left(\log\prod_i x_i-l_0(Q'_1)\right)\in p^2\mathbb Z_p .
$$
Here the invariant log of an element of $F^\times$ is in $p\mathbb Z_p$ by the norm and $\log p=0$. The valuation terms from the second entries cancel (58). Those from $v(c_h)=1$ give $-q_m/m$ since $\sum_{h\ne0}l_m(R'_{bh})=-p\,l_m(Q'_b)$. For $r+s=m$ the coefficient of the log product changes from $1/2$ to $r/m$ on subtracting the exterior form. For $r+s=m+P$ the product incurs the factor $-p$, and there is no term in $\widehat W$. These calculations explain why the common factor from the $b$ sum is needed only modulo $p$.

The boundary $V$ in (59) has only the $r+s=m+P$ contributions in character $m$ modulo $p$. Indeed $K(r,s)$ vanishes modulo $p$ at the lower sum. Its valuation components are zero in this character since the second valuations are multiples of $p$ and the first valuations give a multiple of $p$ by the same sum over $h$. Odd components cannot contribute. The real unit components are read from their local coefficients by regularity. It follows that $\mathcal R_m(V)$ is the sum at $r+s=m+P$ of $K(r,s)a_r q_s\mathcal R_m(V_{P-r}\wedge V_{P-s})$.

Combining everything gives the coordinate expression
$$
 \begin{aligned}
 0={}&-\frac{J}{m!\,n}-\frac{q_m}m
     +\sum_{r+s=m}\frac{K(r,s)}p\frac{r}{m}a_r q_s\\
     &-\sum_{r+s=m+P}K(r,s)a_r q_s
                    \left(\tfrac12+\mathcal R_m(V_{P-r}\wedge V_{P-s})\right)
                      \pmod p .                                              \tag{62}
 \end{aligned}
$$
All indices of summation here are positive even and below $P$.

## Identification with the moment transform

Multiply (62) by $m\,m!\,n$. For $j=p-s$ and $r$ the residue of $m-s$ modulo $P$, use [the computation of $J$](moments.md#eliminating-the-squared-denominators) to get $m B_r(1+d_{nj})A_j$ from the first term. At $s=m$ the second term adds $n A_j$. At $s<m$ the first sum adds $n B_r A_j$. Finally, at $s>m$ the second sum adds
$$
                   n B_r A_j(1+C(P-r,P-s)/r).
$$
Indeed $\tfrac12+\mathcal R_m=(C+r)/m$ and $r!(P-r)!=-1\bmod p$. In this last case $d_{nj}=0$ and $B_r/r=\beta_{n-j}$. Since $m+n=1\bmod p$ the result is precisely (48).

## Tests and limitations

Run `python full.py` with python-flint and assertions enabled. At the 38 regular primes from 11 through 229, the [program](full.py) compares (62) with (48) as polynomials in the orbit invariant before reduction modulo the invariant polynomial. It computes the Jacobi sums with Teichmüller lifts modulo $p^2$, checks both evaluations, then checks the standard pair, the residual line and rank after reduction to the distinct nonstandard orbits. For the 2,013 rows computed, all identities pass. The [three families of symbols](derivative.md#a-third-family-of-global-symbols) do not isolate the first required exterior pair at $(p,n)=(139,70),(211,106)$. The test omits those two rows. The rank with the available rows is $k-1$ at every tested prime, for $k$ distinct nonstandard orbits. This confirms only finite identities between formulas with shared inputs. In particular it does not test (55) or prove full rank at a general regular prime.

[Full.lean](Full.lean) checks the middle exactness step in (50), the coordinate ratio, the cusp and inertia inequalities, the log correction and the final two scalar identities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Full.lean` from `notes/uniform-fermat/lean`. The paired descent, local analysis and rank calculations are not formalized.
