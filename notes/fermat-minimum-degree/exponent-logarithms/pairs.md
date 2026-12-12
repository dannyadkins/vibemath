# Keeping the division of the boundary in the dilogarithm comparison

**Research draft, requiring review.** This is an alternative to interpolating over cyclic quotients in [the derivative calculation](derivative.md). It supplies a necessary identity on the original coordinates, at even character indices from $4$ through $p-3$. It does not by itself compute the identity from specialization multiplicities or prove a rank bound.

## Pairs of symbols and exterior products

Work with $p\ge11$, localizing the abelian groups below at $p$. For an infinite field $L$ of characteristic zero put $W(L)=\bigwedge^2 L^\times$ and let $\mathcal B_2(L)$ be the group on symbols $[u]$, $u\ne0,1$, modulo the five-term relation, with $\partial[u]=u\wedge(1-u)$. Use multiplicative notation inside a wedge and additive notation on exterior products. Set
$$
 \mathcal P(L)=\{(S,w): S\in\mathcal B_2(L),\ w\in W(L),\ \partial S=pw\}
               \big/\{(pA,\partial A)\}.
$$
Keeping $w$ matters when $L$ contains $\mu_p$, since $p$ need not be injective on $W(L)$. This is a group of exponent $p$. With $B(L)=\ker\partial$ the exact sequence is
$$
              0\longrightarrow B(L)/p\longrightarrow\mathcal P(L)
                            \longrightarrow K_2(L)[p]\longrightarrow0.        \tag{50}
$$
Indeed send $(S,w)$ to the class of $w$ modulo the Steinberg relations. If $w=\partial A$, subtract $(pA,\partial A)$. The possible choices of $A$ differ by elements of $B(L)$. Surjectivity follows from the same presentation of $K_2$.

We use two standard inputs as in [the fourth descent](ninth.md#a-comparison-on-the-real-local-field). They are the [weight-two coefficient sequence and the norm-residue comparison](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=491) and [Suslin's exact sequence](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf#page=495). In the first sequence the terms are
$$
 0\longrightarrow K_3^{\rm ind}(L)/p\longrightarrow H^1(L,\mu_p^{\otimes2})
                   \longrightarrow K_2(L)[p]\longrightarrow0.
$$
When $\zeta\in L$ is a primitive $p$th root, the last map on $\zeta$ tensored with a Kummer class of $x$ is $\{\zeta,x\}$, up to simultaneous sign. This follows by taking the product of the weight-one mod-$p$ class in degree zero with the integral class of $x$ in degree one. The coefficient boundary on the first factor gives $\zeta\in L^\times[p]$, and the second factor already lifts. The product on integral classes is the Milnor symbol. In the second sequence $K_3^{\rm ind}(L)$ surjects onto $B(L)$ with kernel the root-of-unity Tor term, ignoring the $2$-part.

For a finite Galois extension $L'/L$ of degree prime to $p$ with $\zeta\in L$, restriction gives
$$
           \mathcal P(L)\simeq\mathcal P(L')^{\operatorname{Gal}(L'/L)} .
$$
Indeed restriction is an isomorphism onto invariants on $K_2[p]$ by transfer and on $H^1$ by restriction and corestriction. Taking invariants is exact at $p$, so the same holds on $K_3^{\rm ind}/p$. The $p$-primary roots of unity do not change, since adjoining the next root would have degree $p$. Thus the same assertion follows for $B/p$ by right exactness and then for (50).

We will also use this for an expression $\partial S=U+pw$ with fixed $U\in W(L)$ and both $S,w$ invariant upstairs. Its class modulo $(pA,\partial A)$ comes from $L$ and is unique there. Indeed $U$ is zero in $K_2(L')/p$, hence also in $K_2(L)/p$ by transfer. Choose a pair with that boundary over $L$, subtract it and apply the preceding result. The arithmetic reason for allowing this version is that different local branches need not individually have boundary zero modulo $p$.

## An exterior form over a tame local field

Use $P=p-1$, $F=\mathbb Q_p(\zeta)$ and $\pi^P=-p$ as [before](ninth.md#statement-and-conventions). Fix an even $4\le m\le P-2$. Consider a finite unramified extension $L_0/\mathbb Q_p$ and $L=L_0(\varpi)$ with $\varpi^e=\pi$, $1\le e\le p-2$. Put $E=eP$, $k=em$. Write $[k]$ for the coefficient at $\varpi^k$ in the basis of powers $0,\ldots,E-1$ over $L_0$. Write $\mathcal O_0$ for the valuation ring of $L_0$.

Represent two nonzero elements by $T^a f(T),T^b g(T)$ evaluated at $\varpi$, with $a,b$ their integer valuations and $f,g\in\mathcal O_0[[T]]^\times$. Take formal logarithms $L_i=[T^i]\log f$ and $M_i=[T^i]\log g$, including the constant logarithms, with branch $\log p=0$. For $t>0$ put
$$
 W_t^*=\frac{bL_t-aM_t}{t}+
            \sum_{\substack{i+j=t\\i,j\ge0}}\frac{j-i}{2t} L_i M_j.
$$
The following exterior form takes values in $L_0/p\mathcal O_0$ and may have denominators:
$$
         W_{m,L}=\sum_{l=0}^2(-p)^l W_{k+lE}^* \pmod {p\mathcal O_0}.          \tag{51}
$$
The quotient in (51) is an additive group, and in general this is **not** a form on power classes.

Here is a proof that the expression is well defined. To bound tails use $i L_i,i M_i\in\mathcal O_0$ at $i>0$ and $L_0,M_0$ as logarithm coefficients in $p\mathcal O_0$ (in this sentence only, $L_0$ in the coefficient list denotes the constant). In the convolution one may use $(j-i)/(2t)=j/t-1/2$ or $1/2-i/t$. If $D=\lfloor\log_p t\rfloor$ and $d=v_p(t)$, the loss is at most $D+d$. Indeed for $i,j>0$ the smaller of $v_p(i),v_p(j)$ is at most $d$, and if they coincide the numerator is divisible by the common power. The valuation terms lose at most $2d$. At $l=3$ the index $k+lE$ is prime to $p$ and below $p^3$. For $l\ge4$ the two bounds satisfy
$$
 D\le2+\lfloor\log_p(l+1)\rfloor,\qquad
 d\le1+\lfloor\log_p(l+1)\rfloor,\qquad D+d<l .
$$
For the second use $t=e(m+lP)$ and $p\nmid e$. The last inequality follows already at $p=11$, splitting off $4\le l\le9$. Thus extending the sum to all $l\ge0$ gives the same value.

By bilinearity on formal lifts, to see independence of the lifts take $a=0$ and $f(\varpi)=1$. By division by the Eisenstein polynomial, $f=1+(T^E+p)H$ with $H$ integral. All $L_i$ for $i<3E$ are integral. Indeed in the term of order $s$ of $\log f$, at most two powers $T^E$ can contribute, so the possible denominator $s$ is absorbed by $p^{\max(0,s-2)}$. In $W_t^*$ write the convolution as
$$
            \frac1t\sum_{i+j=t} L_i\,j M_j-\tfrac12[T^t](\log f\log g).
$$
In the first term and in $b L_t/t$, indices at $l=1,2$ are prime to $p$ and carry a factor of $p$. At $l=0$ all $L_i$ in range are divisible by $p$. The second term sums to zero using the full series, since $\log f(\varpi)=0$ in the sense of evaluating the logarithm series. Its tail separately vanishes modulo $p$ by the same $D+d$ bound for products. This proves independence and hence defines (51) on $W(L)$.


For the [Coleman function](ninth.md#a-comparison-on-the-real-local-field) $\mathcal D(x)=\operatorname{Li}_2(x)+\tfrac12\log x\log(1-x)$ one has
$$
               [k]\mathcal D(A)\equiv W_{m,L}(\partial A)
                                         \pmod {p\mathcal O_0}.              \tag{52}
$$
For $[x]$ with $x,1-x$ units, choose lifts $f,1-f$. Integrate the differential $\tfrac12(\log f\,d\log(1-f)-\log(1-f)\,d\log f)$ from the constant. Its coefficient in every positive degree is $W_t^*$. For $v(x)>0$, take $x=T^a f$ and $g=1-T^a f$. Differentiate the ordinary series for $\operatorname{Li}_2(T^a f)$ first. In addition to the unit expression the derivative contributes $-a\log(g)\,dT/T$. At evaluation $\log\varpi=0$, so the extra coefficient is precisely $-a M_t/t$. Use reflection or inversion to cover the other valuations. The power series converge on the open unit disk and the preceding tail bound gives (52). This proof uses the usual five-term, reflection and inversion identities for the Coleman function with fixed branch.

In particular
$$
      (S,w)\longmapsto [k]\mathcal D(S)/p-W_{m,L}(w)
                    \pmod{p\mathcal O_0}                                    \tag{53}
$$
passes to $\mathcal P(L)$, since adding $(pA,\partial A)$ gives zero change by (52). This also holds for pairs with fixed extra boundary $U$. On pairs over $F$ it gives the same expression as for $e=1$ and $L_0=\mathbb Q_p$. Simply substitute $T^e$ into both formal lifts. Both the derivative indices and the integer valuations in $W_t^*$ are multiplied by $e$. By this compatibility the restriction on pairs only needs to be checked in the small field.

## An identity on Fermat coordinates

Let $p$ now be regular, $K=\mathbb Q(\zeta)$ and let $D$ be a rational effective divisor of torus points $(x_i,y_i)$ on $x^p+y^p=1$ of degree at most $p-2$. Work in the compositum $B$ of $K$ with the normal closure of all these coordinates. The extension over $K$ is Galois of degree prime to $p$ by the degree bound. Write indices on $\zeta$ modulo $p$. For $b,h\ne0$ set
$$
 c_h=1-\zeta^h,\quad z_{ib}=\frac{-\zeta^b y_i}{1-\zeta^b y_i},\quad
 u_{ib}=\frac{x_i}{1-\zeta^b y_i},\quad
 R_{bh}=\prod_i\frac{1-\zeta^{b+h}y_i}{1-\zeta^b y_i}.
$$
No denominator vanishes, and
$$
 1-c_h z_{ib}=\frac{1-\zeta^{b+h}y_i}{1-\zeta^b y_i},
 \qquad \prod_{h\ne0}(1-c_h z_{ib})=u_{ib}^{\,p}.
$$
Choose integers $\lambda_b$ reducing to $b^{-m}/P$ modulo $p$. Put
$$
 \begin{aligned}
 S&=\sum_{b,h\ne0}\lambda_b\sum_i[c_h z_{ib}],&
 w&=\sum_{b\ne0}\lambda_b\sum_i z_{ib}\wedge u_{ib},\\
 U&=\sum_{b,h\ne0}\lambda_b c_h\wedge R_{bh}\ \in W(K).
 \end{aligned}
$$
Thus $\partial S=U+pw$ exactly, and $(S,w)$ is invariant over $K$. The point of summing the $p-1$ terms in $h$ is that the remaining exterior product of point coordinates has an explicit division by $p$.

Choose a pair $A,\Gamma$ over $K$ such that
$$
 \partial A+p\Gamma=U,\qquad
 \operatorname{tame}_{\mathfrak q}(\Gamma)=
        \prod_{b,h\ne0}c_h^{\lambda_b v_{\mathfrak q}(R_{bh})/p}
                        \quad(\mathfrak q\nmid p).                           \tag{54}
$$
In this formula use reduction in the residue field, localized at $p$, and tame symbol $x^{v(y)}/y^{v(x)}$ on $x\wedge y$, ignoring signs. The valuations of $R_{bh}$ outside $p$ are multiples of $p$. Indeed upstairs at a pole of $y_i$ the ratio is a unit. If $y_i$ is integral, at most one of the $1-\zeta^a y_i$ is nonunit and their product is $x_i^p$. On descending, all ramification indices are prime to $p$.

Such a choice always exists. Since $U$ dies in $K_2(B)/p$, it dies in $K_2(K)/p$ by transfer. Choose any expression in the first equation of (54). Taking tame symbols shows that the discrepancy in the second equation lies in $\mu_p$, and only finitely many primes occur. Adding $\zeta\wedge a$ to $\Gamma$ does not change $p\Gamma$. Its tame symbol at $\mathfrak q$ is $\zeta^{v_{\mathfrak q}(a)}$. The required valuations modulo $p$ can be prescribed at all primes away from $p$ simultaneously by the class-number hypothesis. In fact the ideal with prescribed valuations can be made principal by multiplication by a $p$th power of a fractional ideal.

At a place of $B$ away from $p$ use its own valuation. The tame symbols of $w+\Gamma$ cancel. For the contribution of one point and one $b$, use (54) upstairs, which raises the prescribed symbols to the relative ramification index. One can then distribute the prescribed exponents over the individual points by the valuation calculation above.

* At a pole of $y_i$, both $z_{ib},u_{ib}$ are units and there is no correction.
* When $y_i$ reduces to zero, the tame symbol of $z_{ib}\wedge u_{ib}$ is $\bar x_i^{-v(y_i)}$, independent of $b$, and $\bar x_i^p=1$. This term disappears since $\sum_b\lambda_b=0\bmod p$.
* Suppose $y_i$ reduces to $\zeta^{-a}$ and write $s=v(x_i)>0$. For $a\ne b$ one has $\bar z_{ib}=1/c_{a-b}$ and $v(u_{ib})=s$. The correction is $c_{a-b}^s$.
* For $a=b$ the two valuations are $-ps,(1-p)s$. The tame symbol is the reduction of $(z_{ib}^{1-p}u_{ib}^{p})^s$, namely $p^s$, since $(1-y_i^p)/(1-\zeta^b y_i)$ reduces to $p$. Each $h\ne0$ contributes $c_h^{-s}$ to the correction, giving $p^{-s}$.
* At all other places for this point the arguments are units.

By (50) the class $(S-A,w+\Gamma)$ descends to $\mathcal P(K)$. Its image in $K_2(K)[p]$ is unramified away from $p$ by the tame-symbol calculation, since residue extension is injective on $\mu_p$ and the ramification indices are prime to $p$. Its character-$m$ component is zero. To check this last assertion lift the character component via the coefficient sequence to $H^1(K,\mu_p^{\otimes2})$ in character $m$, which amounts to a Kummer class of character $m-1$. By the product description above, trivial tame symbols mean its valuations are multiples of $p$ away from $p$. The unique place at $p$ is excluded by character. Regularity now gives a unit class. The odd character $m-1\ne1$ cannot occur in the units, since the quotient of a unit by its complex conjugate is a root of unity. The same proof with zero $K_2$ image kills character $m$ in $K_3^{\rm ind}(K)/p$ and hence in $B(K)/p$. Therefore
$$
                      (S-A,w+\Gamma)^{(m)}=0\quad\text{in }\mathcal P(K).     \tag{55}
$$

## Localization without a bound on the common ramification index

At $p$ partition the points into $\mathbb Q_p$-orbits $D_j$ and form $S_j,w_j,U_j$ by the same formulas on each orbit. Then $U_j$ is over $F$. Each orbit lies in a Galois extension $L_j/\mathbb Q_p$ of degree prime to $p$ as in (51), with $e=e_j\le p-2$. Indeed the point field has degree at most $p-2$, with tame ramification index $r$ and residue degree $f$. Over a suitable unramified extension its ramification is obtained by adjoining a root of $-p$ of degree $r$. One may adjoin the $r$th roots of the residue unit and the required roots of unity to the residue field and use Hensel lifting. The unramified degree can be taken prime to $p$, since $r,f<p$ and adjoining the roots of unity has degree dividing $\varphi(rP)$. One can take $e_j=r/\gcd(r,P)$. In particular $\varpi^{e_j}=\pi$ is possible after this enlargement.

For an exterior product over $F$ abbreviate $W_{m,F}$ by $W_m$. The claim is
$$
 \boxed{
 \frac{[m]}p\left(\sum_j\mathcal D(S_j)-\mathcal D(A)\right)
        = W_m(\Gamma)+\sum_j W_{m,L_j}(w_j) \pmod {p\mathcal O_0}\ . }         \tag{56}
$$
The coefficient on the left is taken in $F$ and the residue on the right may be read in a common unramified extension. The orbit sums of $\mathcal D$ lie in $F$ by equivariance. In particular the coefficient $[k]$ for an orbit in $L_j$ is $[m]$ on its sum.

To prove this, descend each $(S_j,w_j)$ with fixed extra boundary $U_j$ to a pair over $F$ by the variant of (50). By (52) its value (53) does not change in passing to this representative. Add the representatives over $F$ and subtract $(A,-\Gamma)$. This gives a pair of ordinary boundary type over $F$. In a common finite Galois extension of $F$ containing all $L_j$ and a completion of $B$, the result is precisely the restriction of the global class. This extension has degree prime to $p$, so restriction is injective. Thus its character-$m$ part is zero already over $F$ by (55). This argument uses no bound on the ramification of the common extension.

On $\mathcal P(F)$ the value (53) kills every character other than $m$. Indeed $\pi\mapsto\omega(a)\pi$ acts by $\omega(a)^m$ on the coefficient and on (51), as is seen by scaling the formal variable in the lifts, where $\omega$ is the Teichmüller lift. The value has exponent $p$ because the source does. Applying (53) proves (56).

The role of (54) is to make the right comparison depend only on exterior data in $K$. In particular the value $[m]\mathcal D(A)/p+W_m(\Gamma)$ is independent of the choice there. To compute (56) from residue orbits one must further control the dependence on the $p$-adic lifts of the point coordinates. No sufficiency assertion for the minimum follows from (56).
