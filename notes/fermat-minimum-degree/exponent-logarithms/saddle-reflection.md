# Reflection at a moving critical point

**Research draft.** Fix any integer $C\ge1$. For every sufficiently large regular prime $p$, let $g=(p-1)/2$. On $X^p+Y^p+Z^p=0$, through degree $g+C$, we obtain both conclusions below with **no multiplicity restrictions**.

1. Two rational effective divisors with identical reduction at the exponent prime are equal.
2. For a noncuspidal closed point, all coordinate permutations are Galois conjugates. Except for the standard degree-two point, the degree is a multiple of six and the point field has an $S_3$ subgroup of automorphisms.

Reductions here are multisets of geometric points, as in the [first comparison](rigidity.md#the-first-differing-digit). The improvement over the [parity argument](parity-kernel.md) is that arbitrarily large clusters are allowed everywhere. A permutation-invariant reduction with nonstandard nodes could still lift to a point. This argument gives no practical prime threshold. The analytic proof and its arithmetic inputs need independent review.

We begin with a characteristic-zero obstruction to a formal series having a prescribed rational logarithmic derivative. The auxiliary absolute value at **two** has $|2|=1/2$.

## Formal columns

Let
$$
 P(z)=\prod_{i=1}^3(1-l_i z),\qquad V(t)=\int_0^t\frac{dz}{P(z)},
 \qquad h(t)=\int_0^t V(s)\,ds .
$$
Write $z(v)$ for the inverse of $V$, $G(v)=\int_0^v z(w)\,dw$, $H(v)=2G(v)/v^2$. Thus $z'=P(z)$ and $h=tV-G(V)$. For integers $e\ge0$ put
$$
 K_e(t)=e!\operatorname{Res}_{v=0}\frac{dv}{(tv-G(v))^{e+1}}
 = L_e\,t^{-2e-1}\sum_{i=0}^e
    2^i\frac{(e)_{\underline i}}{(2e)_{\underline i}}
              [v^i]H(v)^{e-i}\,t^i,\qquad L_e=(2e-1)!! .                    \tag{247}
$$
Indeed take $e![v^e](t-G(v)/v)^{-e-1}$. Falling factorials of length zero and $L_0$ are one.

For $2b\notin\mathbb Z$ set $L_b=1$, $L_{e-1}=L_e/(2e-1)$ down the progression starting at $b$. Use the right side of (247) with infinite upper limit for $e=b,b-1,\ldots$. With arbitrary constants $a_m$ and $a_0=1$ define
$$
                  F_j(t)=\sum_{m\ge0}a_m K_{b-j-m}(t),\qquad j\ge0 .
$$
All the series have a common formal factor $t^{-2b-1}$. The $j$th starts at relative degree $2j$. At any fixed relative precision, identities rational in $b$ after removing the common powers and leading factor can be proved using all sufficiently large integers $b$, with the ordinary double factorial normalization divided by $L_b$.

### Two formulas at the saddle

For a function $f(z)$ let
$$
 \mathcal D_t f(z)=P(z)\partial_z\frac{f(z)-f(t)}{z-t},
 \qquad c_k(t)=(-1)^{k+1}(\mathcal D_t^k V)(t)\quad(k\ge1).
$$
The final evaluation sets $z=t$ after the operations with $t$ fixed. Then
$$
          F_j'=-V F_{j-1}+\sum_{k\ge1}c_k F_{j-1+k}\quad (j\ge1).           \tag{248}
$$
Indeed denote (247) with a numerator $f(z(v))$ by $K_e[f]$. Differentiation gives $K_e'=-K_{e+1}[V]$. Integration by parts gives $K_{e+1}[f]=f(t)K_{e+1}-K_e[\mathcal D_t f]$. Iterate at large integer indices, then use the rational identity principle above. The order of the remainder increases by two per step relative to the initial pole since the divided differences are regular in both variables.

Let $q(t)=\sqrt{2h(t)}=t+O(t^2)$ and $\sigma(t)=q^{-1}(-q(t))$, using the compositional inverse. Write $M_j=F_j/F_0$. We claim
$$
 M_1(\sigma(t))=\frac{\sum_{n\ge0}E_n M_{1+n}(t)}
                       {\sum_{n\ge0}E_n M_n(t)},\qquad
 \sum_{n\ge0}E_n Z^n=\exp\left(\sum_{n\ge1} Z^n
                        \int_t^{\sigma(t)} c_{n+1}(w)\,dw\right).              \tag{249}
$$

Near $v=V(t)$ introduce $w$ by
$$
 tv-G(v)=h(t)-w^2/2,\qquad
 w=(v-V(t))\sqrt{\frac{2(G(v)-G(V(t))-t(v-V(t)))}{(v-V(t))^2}} .
$$
The square root has constant term one. At $v=0$ we have $w=-q(t)$. Put
$$
               D_n(t)=(-1)^n(2n-1)!![w^{2n}]\frac{\partial v}{\partial w}.
$$
In particular $D_0=P(t)^{-1/2}$. We have
$$
           K_e(t)=\sum_{n\ge0}D_n(t)L_{e-n}q(t)^{-2e-1+2n}.                  \tag{250}
$$
For the verification at large integral $e$, (247) takes the $e$th derivative of the inverse derivative $dv/ds$ at $s=0$ for $s=tv-G(v)$. Substitute $w=-\sqrt{q^2-2s}$, so $dv/ds=-(dv/dw)/w$. Even powers $w^{2n}$ in $dv/dw$ give exactly the stated terms through any fixed precision, by differentiating $(q^2-2s)^{n-1/2}$. Odd powers $w^{2n+1}$ give polynomials of degree $n$ in $s$, killed when $n<e$. Terms of index at least $e$ in either list cannot affect the fixed precision as $e$ tends to infinity, by their powers of $q$. This proves (250) by continuation of coefficients.

For $D(t,Z)=\sum D_n Z^n$ we have
$$
                    \partial_t D=D\sum_{k\ge1}c_k Z^{k-1}.
$$
Differentiate (250) and use $q q'=V$ to get exactly the first term of (248) from the powers of $q$. For the rest, a discrepancy $B_n(t)$ at coefficient $Z^n$ would give $\sum_n B_n(t)(L_{e-n}/L_e)q^{2n}=0$ identically in $e$. At each precision the finitely many rational functions $L_{e-n}/L_e$ are independent by their distinct orders at infinity. Thus all discrepancies vanish. Now $D(\sigma,Z)/D(t,Z)$ is the series of (249) times the scalar $D_0(\sigma)/D_0(t)$. Divide all $F_j$ by $q^{-2b-1}$ before substituting $\sigma$. The remaining powers of $q$ are even so that the substitution only changes $D$ in (250). Multiplication by $Z^n$ on $D$ shifts the list $F_j$ to $F_{j+n}$. Cancelling the common scalar proves (249).

## A test on discs at two

Work over a finite extension of $\mathbb Q_2$, enlarging it as needed, and assume $|l_i|\le1$. Put $r_*=2^{-2/3}$. Write $1/P=\sum p_i t^i$ with $p_0=1$. On any disc $|t|\le r\le r_*$ with $\|V\|_r\le r$, the formal reflection converges. More precisely $\sigma=t+\Delta$, where $\Delta/V$ is an analytic unit of constant norm $1/2$ on the disc. For norms we use Gauss norms, extending multiplicatively to rational functions. A disc of center $a$ and radius $\rho$ gives $\|\sum f_i(t-a)^i\|=\max |f_i|\rho^i$ on polynomials.

To verify the claim, solve
$$
        0=V(t)+\frac{\Delta}{2P(t)}
                 +\sum_{i\ge2}\frac{[(w-t)^{i-1}](1/P(w))}{i(i+1)}\Delta^i
$$
by iteration after isolating the linear term. This is $(h(t+\Delta)-h(t))/\Delta=0$. The Taylor coefficients of $1/P$ here are integral power series in $t$. On $\|\Delta\|\le r/2$ the nonlinear terms after multiplication by $2P$ have Lipschitz constant at most $\sup_{i\ge2}(i+1)(r/2)^{i-1}/2<1$, since one of $i,i+1$ is odd. This proves convergence and the unit claim by factoring out $\Delta$ from all but the first term. Its linear part is $\Delta=-2t+O(t^2)$, giving the required branch.

Useful bounds valid on the open unit disc are
$$
                  \|c_k\|\le B_k,\qquad
               B_k=2^{\lfloor\log_2(2k+1)\rfloor}.                          \tag{251}
$$
They also hold for every Taylor coefficient on translating to an interior point. Expand $V(z)$ **about $t$**. The coefficient of $(z-t)^m$ for $m>0$ is an integral power series in $t$ divided by $m$. Application of $\mathcal D_t$ lowers the power of $z-t$ by at most two. Hence only $m\le2k$ can contribute on evaluation. This proves (251).

Suppose now that $R=F_0'/F_0$ is rational and put $M=|2b|\ge2$. We will apply the following test along a path of discs.

* First increase the radius about zero from arbitrarily small positive radii to $r\le r_*$, with $\|V\|\le\rho$ at each radius $\rho$.
* Optionally recenter the last disc at $a$ with $|a|=r$ and decrease the radius to a positive endpoint.
* Throughout, with $s=\|V\|$ on the current disc, require
$$
                  \|R\|=M/\rho,\qquad s/2<\rho,\qquad s\le r .              \tag{252}
$$

At either endpoint of interest (the turn, or the end of the decreasing part), take $\rho$ in the value group after extension. In coordinate $T=(t-a)/\lambda$ with $|\lambda|=\rho$ and with center zero on the increasing part, form the reduction of $-V/R$ after scaling it to Gauss norm one. **This rational function of $T$ has derivative zero in characteristic two.**

### Convergence of the transported ratios

For clarity, we prove the test including the continuation involved. In the completed Gauss field at each disc put $\tau=\rho s/M$. Solve
$$
 M_0=1,\qquad
 M_j=R^{-1}\left(-V M_{j-1}-M_j'+\sum_{k\ge1} c_k M_{j-1+k}\right),
                         \qquad j\ge1.                                      \tag{253}
$$

Use the ball $\|M_j\|\le\tau^j$ with the supremum distance weighted by $\tau^{-j}$. In one update use the **new** entry at $j-1$ and the old entries for the differentiated term and sum. The first term has operator norm one after weighting. The others together have norm at most
$$
          \max\left(\frac1M,\frac{\rho}{M}
                             \sup_{k\ge1}B_k\tau^{k-1}\right)<1.
$$
Indeed differentiation costs at most $1/\rho$, $\tau\le r_*^2/2<1/5$ and the supremum is two. These bounds follow for rational functions by the product and quotient rules and pass to the completion. Thus by induction up the list one update preserves the ball and is a strict contraction with that same uniform bound. Starting at zero for positive indices gives a unique limit. In particular
$$
                       \|M_1+V/R\|<\tau,\qquad \|M_1\|=\tau.                \tag{254}
$$

Near zero this agrees with the formal ratios of (248). Indeed on a sufficiently small closed disc at zero, $R^{-1}$ is analytic with order one, and the iterations preserve analyticity with orders at least $2j$. Coefficientwise uniqueness follows from the differential equation before dividing by $R$. At degree $m-1$ the diagonal for the coefficient of degree $m$ in $M_j$ is $m-2b-1\ne0$, and the terms on the right use smaller degrees.

For $\Delta=\sigma-t$ on the path, $\|\Delta\|=s/2<\rho$. Write $\delta=\|\Delta\|/\rho<1$. The antiderivatives in (249) can be expanded starting at $t$. By (251) their norms are bounded by $B_{n+1}\|\Delta\|$ since $|1/i|\|\Delta\|^{i-1}\le1$. Hence the norm of the exponent in (249), weighting $Z$ by $\tau$, is at most
$$
                  4\tau\|\Delta\|\le (4\rho\tau)\delta\le\delta/2.
$$
Here $\sup_{n\ge1}B_{n+1}\tau^{n-1}=4$ and $4r_*^3/2=1/2$. The exponential converges with $\sup_{n\ge1}\|E_n\|\tau^n\le\delta/2$, by $|1/i!|\le2^{i-1}$. The left side of (249) is interpreted by Taylor expansion in $\Delta$, which converges since its divided derivative of order $i$ costs at most $\rho^{-i}$. This last estimate follows by expanding a rational function after $t\mapsto t+X$ in the Gauss field. For a polynomial it follows by the binomial theorem and for an inverse polynomial by the geometric series.

### Propagating the identity

After cross multiplying (249), both sides are limits of rational functions of $t$ whose poles belong to a **fixed finite set**, uniformly on each closed subpath away from radius zero. Indeed $V,c_k,\Delta$ and their divided derivatives have polynomial approximations on the initial closed disc. The iterations in (253) add only the poles of $R^{-1}$. Each fixed entry of each update is obtained by finitely many forward steps and convergent tails with uniform bounds as above. Differentiation is bounded on each such subpath. The divided derivatives used for the substitution and the sums and exponential on the right also admit these approximations, since $\delta$ has maximum less than one on the compact subpath. The same approximants work along both pieces.

For completeness, a limit of this kind vanishing at one disc vanishes all along the path. On an interval of radii about one center, split at the finitely many distances of the allowed poles from that center. On each open interval the approximants have Laurent expansions with identical coefficient lists across radii, by expanding each partial fraction on the appropriate side. Each coefficient times the corresponding power of the radius is bounded in norm by the Gauss norm, including the limiting bounds at either endpoint by continuity. Thus if the approximants tend to zero in norm at an endpoint, each fixed Laurent coefficient tends to zero. At an interior radius uniform convergence gives convergence in the Laurent series norm, so the limit there is zero as well. Continuity of the limiting norm gives the other endpoint. The two pieces meet in the same Gauss norm. This proves the assertion, starting on a small disc where the formal identity holds.

Consequently
$$
                \|M_1(t+\Delta)-M_1(t)\|\le\tau\delta/2 .
$$
Terms of Taylor order at least two on the left have norm at most $\tau\delta^2$. Thus $\rho\|M_1'\|<\tau$. By (254) the scaled reduction of $-V/R$ is that of $M_1$, and has derivative zero as claimed. Reduction here needs only rational approximation to strictly smaller norm. Divided derivatives of order one commute with reduction in the normalized coordinate.

## A forced partner

Suppose the rational logarithmic derivative $R$ is a finite sum of simple fractions, with residue $-2b-1$ at zero and all residues of norm at most $M=|2b|\ge2$. Call a pole maximal if its residue has norm $M$. Assume either $|p_1|=1$ or $|p_3|=1$. Set
$$
                     r_0=\min\{1/(2|p_1|),r_*\},
$$
taking the first number as infinity if $p_1=0$. On discs about zero up to this radius, $\|V\|_\rho=\rho$. Indeed
$$
                  V=t+p_1t^2/2+p_2t^3/3+p_3t^4/4+\cdots .
$$
All terms beyond the fourth have norm strictly less than $\rho$, since $|1/(i+1)|r_*^i<1$ for $i\ge4$ (check $4,5$, then use $(i+1)r_*^i$ from six on). At $r_0$ at least one of the quadratic and quartic terms attains the leading norm.

There must be another maximal pole within $|t|\le r_0$. Otherwise $\|R\|=M/\rho$ along this path, with normalized reduction at $r_0$ proportional to $1/T$, since all other terms have strictly smaller norm. But then the normalized reduction of $-V/R$ has a nonzero term of degree three or five, contradicting the derivative test.

Let $r$ be the smallest distance to another maximal pole and take such a pole $a$, so $|a|=r\le r_0$. Suppose
$$
                |a-a'|\ge r\quad\text{for all other maximal poles }a'.       \tag{255}
$$
Then **$V(a)=0$**. Indeed up to radius $r$ about zero, (252) holds. At $r$ the reduction of $R$ retains the pole at zero, since maximal poles at distance $r$ have nonzero reduced coordinates. On decreasing the radius $\rho$ about $a$, the term there strictly dominates for $\rho<r$ by (255). Throughout this piece
$$
                         s=\max(|V(a)|,\rho).
$$
For the upper bound, at radius $r$ the translated coefficients of degree $i\ge1$ have norm at most $r^{1-i}$, and for equality the linear coefficient $1/P(a)$ is a unit. If $V(a)\ne0$ stop at any radius $|V(a)|/2<\rho<|V(a)|$ in the value group after extension. Condition (252) holds all the way. At this endpoint $V$ reduces to a constant after scaling, and $R$ to a multiple of $1/T$. This gives a linear reduction of $-V/R$, again impossible.

## The geometry of the nodes

Now use a nonempty finite set $\mathcal X$ of distinct algebraic numbers outside $\{0,1\}$. Assume the following data.

* The set is stable under $x\mapsto 1-x$ and $x\mapsto 1/x$ and has a fixed-point-free permutation $x\mapsto y_x$. Every member is irrational over $\mathbb Q$.
* There are algebraic weights $b_x$ with $\sum_x 2b_x$ an odd integer. The weights differ by integers along the indicated permutations and every orbit of the first two permutations has even size.

Choose an embedding at two. Then $M=\max_x |2b_x|\ge2$. Indeed within each even orbit the sum of the $2b_x$ has norm at most $\max(M/2,1/2)$ by subtracting a common value. The nodes of maximal norm of weight form a stable subset $\mathcal X_0$.

For each $x\in\mathcal X_0$ set $y=y_x$. In a variable $u$ use
$$
 t=m\frac{u-x}{u-y},\qquad
 (l_1,l_2,l_3)=\frac1m\left(1,\frac yx,\frac{1-y}{1-x}\right),\qquad
 |m|=\max\left(1,\left|\frac yx\right|,\left|\frac{1-y}{1-x}\right|\right).
                                                                            \tag{256}
$$
One may take $m$ equal to an entry of largest norm before division. We claim it is impossible to have at **every** such $x$ a series $F_0$ as in (247) with $b=b_x$, this $P$, and logarithmic derivative
$$
     R(t)=\frac{Q'(t)}{Q(t)}-\sum_{z\in\mathcal X\setminus\{y\}}
                   \frac{2b_z+1}{t-t_z},\qquad
              t_z=m\frac{z-x}{z-y},\qquad Q\in\overline{\mathbb Q}(t)^*,
              \quad\operatorname{ord}_0 Q=0 .                                \tag{257}
$$
The rational factor and column coefficients may depend on the node. The maximal poles are precisely the finite images of $\mathcal X_0$.

Choose $x$ as follows. If any member of $\mathcal X_0$ has norm less than one, restrict to the members of smallest norm $d<1$. Otherwise take the whole subset, on which $|x|=|1-x|=1$ by stability, and set $d=1$. Within the chosen list take a closest pair and use one endpoint $x$. For a singleton take its only member.

If $d<1$, then $|y|\ge d$, $|m|=|y|/d$, and $|p_1|=1$. For $|y|>d$ the middle entry in (256) dominates strictly before division. For $|y|=d$ the first and last entries before division cancel in the residue field, leaving a unit. If $d=1$ all three $l_i$ are units. When $p_1$ reduces to zero, $p_3$ reduces to $l_1l_2l_3$ by expanding $1/P$, so $|p_3|=1$.

For $|t|\le r_0$ we have
$$
 \left|\frac{u-x}{x}\right|,\quad
 \left|\frac{u-x}{1-x}\right|\ \le |t|,\qquad
 |u-u'|=\frac{|x-y|}{|m|}|t-t'|                                             \tag{258}
$$
by inverting (256), since $|x-y|\le d|m|$ and $|t|<|m|$. Thus any other maximal pole in this disc comes from the chosen list. It exists by the forced partner argument. This also disposes of the singleton case. For a nearest such pole $a=t_z$, condition (255) follows from the closest pair choice and the distance scaling in (258). Therefore $V(a)=0$.

This last equality is impossible. Direct differentiation gives, with $A=-x(1-x)/(x-y)^2$,
$$
            V(t)=Am\left(y\log(u/x)+(1-y)\log((1-u)/(1-x))\right).           \tag{259}
$$
Both logarithms are given by their convergent series on the disc. At $u=z$ this is an algebraic linear relation between two $2$-adic logarithms of algebraic numbers. By the [Baker–Brumer theorem, Theorem 4.3 in Dasgupta](https://msp.org/ent/2023/2-1/ent-v2-n1-p05-p.pdf#page=23), two such logarithms independent over $\mathbb Q$ are independent over the algebraic numbers. Since $y$ is irrational and $y\ne0,1$, a rationally dependent pair satisfying this relation must have **both logarithms zero**. For a unit $1+w$ with $|w|\le r_*$ and logarithm zero we have $(1+w)^2=1$. Indeed $|2w+w^2|<1/2$ and on this smaller disc the first term of the logarithm strictly dominates. Thus $z/x$ and $(1-z)/(1-x)$ must each equal $1$ or $-1$. As $z\ne x$ both would have to be $-1$, contradicting $z+(1-z)=1$. This proves the claim about (257).

## Application to the Fermat comparison

Suppose an unbounded increasing sequence of regular primes exhibits failures at fixed $C$. Use the first differing digit for two divisors with the same reduction, or the two ordered, padded comparisons for a single Galois orbit, exactly as in the [interval proof](quarter-det.md#from-a-failure-to-a-small-matrix). In the latter case use a failed comparison, taking the second only after success of the first. Write $K$ for the unpadded cusp count. Recall three inputs.

* By [symmetry in reduction](../cyclotomic-reduction/exponent-orbits.md) each torus multiplicity $s_x$ is constant under permutations and Frobenius, and $s_x\le g$.
* By [(239)](quarter-det.md#from-a-failure-to-a-small-matrix), with the costs there,
$$
  K+2\sum_{x\notin\mathbb F_p}\min(2s_x,7)
       +2\sum_{x\in\mathbb F_p}(s_x+\min(s_x,6))<4C+8 .
$$
* By [the lower moments](fourth-lift.md#a-comparison-in-terms-of-the-reductions) the rational function $W=W_{-3}$ for the comparison is nonzero. It vanishes on the sampled arguments, allowing omission of the occupied prime-field nodes. At each $x$ outside the prime field its terms of positive pole order come from the [columns](rigidity.md#the-first-differing-digit) $(u-y)^i B_{i-3}(x;u)$, $3\le i<s_x$, with $y=x^p$.

Thus the number of nodes, the cusp mass even after padding and the prime-field mass are bounded. Pass to a subsequence with a fixed list of nodes and fixed permutations of the list, separating bounded multiplicities from those tending to infinity. Call the latter nodes $\mathcal X$. For each such node the largest occupied column index $i_x\ge3$ exists eventually, and
$$
             s_x-1-i_x=O_C(1),\quad b_x=i_x-3,\qquad
                              \sum_{x\in\mathcal X} 2b_x=p+B               \tag{260}
$$
with a fixed odd integer $B$ after further restriction. Indeed the pole at $x$ has exact order $2(i_x-3)+1$ by [(23)](poles.md#the-five-sets-of-columns), with cost zero if there is no such column. All other costs are bounded along the sequence. The total must be at least $p-O_C(1)$ by the sampled zeros, whereas the full allowance twice the degree is at most $p+2C-1$. For the bound on the individual deficits one may include **all** nodes before separating the list, assigning the full cost $2s_x$ to every other torus node. These observations also give $\mathcal X\ne\varnothing$. Differences of $b_x$ along each permutation are fixed integers on a subsequence. The coordinate permutation orbits here have size two or six, since the three equal-coordinate nodes are in the prime field.

### Extracting bounded data

By clearing the other poles and the omitted arguments, write
$$
             W(u)=\frac{(u^p-u)N(u)}
                       {D(u)\prod_{z\in\mathcal X}(u-z)^{2b_z+1}}.            \tag{261}
$$
Here $D$ has bounded degree along the sequence, with $D(x)\ne0$ on $\mathcal X$. Include factors at $0,1$ to ensure divisibility there as well. The degree allowance at infinity is bounded, so (260) bounds $\deg N$. Exact pole orders give $N(x)\ne0$. Throughout, $y=y_x$ is another member of $\mathcal X$.

For the local change of variables use (256), initially with $m=1$. More generally any nonzero $m$ works. Vary $X$ near $x$ and take
$$
 v=Am\left(y\log(X/x)+(1-y)\log((1-X)/(1-x))\right),\quad
 z=m(X-x)/(X-y).
$$
By (259) we have $dz/dv=P(z)$. In fixed finite precision at large primes these are truncated series. For the entire derivative calculation one can use just the rational differential operator. With $y$ held fixed, the initial term of (23) and the operator are
$$
 \frac{X-y}{u-X}=\frac{m(x-y)}{(u-y)(t-z)},\qquad
 \frac{X(1-X)}{u-X}\partial_X
       =\frac{-Am^2(x-y)}{(u-y)(t-z)}\partial_v .
$$
The $e$th power of $(t-z)^{-1}\partial_v$ on $(t-z)^{-1}$ at zero is $K_e$ by inversion of $tv-G(v)$. This identity also works for $e\le g-1$ by lifting and reducing, since the inverse calculation needs only $G$ through degree $e+1$ and $2e<p$. Replacing $X^p$ by $y$ is valid for these derivatives. Therefore
$$
           (u-y)^i B_{i-3}(x;u)=m(x-y)(u-y)^2
                              (-Am^2(x-y))^{i-3} K_{i-3}(t).                 \tag{262}
$$

At each $x$ divide (261) by $(u-y)^2$, multiply by $t^{2b_x+1}$ and normalize the constant term to one. At any fixed precision and all sufficiently large primes this gives on the column side exactly $t^{2b_x+1}F_0(t)$ from (247), with $b=b_x$. Use the leading double factorial to normalize and absorb column scalars in $a_j$. All other nodes and regular terms disappear to this precision. Since $b_x\to\infty$ and $2b_x<p$, the fixed initial falling factorials and ratios of double factorials used are units.

On the product side $u^p-u=y-u$ to the required precision. The result after normalization is a series with constant term one obtained from a bounded rational factor times
$$
                 \prod_{z\in\mathcal X\setminus\{x,y\}}
                            (1-t/t_z)^{-2b_z-1}.                             \tag{263}
$$
Indeed $u-z$ is a linear numerator over $1-t/m$. The factor at $y$ has constant numerator and the one at $x$ has numerator proportional to $t$. The total power of $1-t/m$ from all inverse factors is $p+B+|\mathcal X|$ by (260), and the $p$ part disappears in fixed precision. All remaining rational factors are units at zero.

### A specialization retaining irrationality

Here are the details of passing to characteristic zero. Keep only finitely many variables, the nodes, weights and coefficients of the normalized bounded rational factors (numerators and denominators with constant term one). For each node and each coefficient precision solve for $a_j$ successively from degree $2j$. The coefficient on the diagonal is $L_{b-j}/L_b$, nonzero wherever the relevant factors are units. Clear denominators in all the remaining coefficient equations. Each of the resulting polynomials over $\mathbb Q$ vanishes eventually on the sequence of data in the algebraic closures of the prime fields. This is also true for the equations of the permutations, for the integer differences of weights and for $\sum 2b_x=B$. Use $m=1$ in these equations. Replacing $m$ by any nonzero scalar afterwards merely rescales the variable, since $P_m(z)=P_1(z/m)$, $G_m(v)=m^2G_1(v/m)$ and the relative coefficient at index $i$ inside (247) scales by $m^{-i}$. The free $a_j$ then scale by $m^{-2j}$.

Take a diagonal subsequence on which every rational polynomial in this finite list of variables either vanishes eventually or is nonzero eventually. The eventual vanishing ideal is prime since the product of two eventually nonzero values stays nonzero. Take the fraction field of its quotient ring. We explain why there is a specialization of the variables to algebraic numbers satisfying **all** equations of the ideal and retaining the distinct nodes outside $\{0,1\}$, with every node irrational.

Choose a transcendence basis of this finitely generated field over $\mathbb Q$ and a primitive element over the resulting rational function field. Write the variables as rational functions in the basis and element, with the latter satisfying its monic separable minimal polynomial. The basis and element themselves are fractions in the original variables. All denominators, including those for the coefficients of the minimal polynomial, and the derivative at the element are eventually nonzero on the subsequence. All the finitely many equations for this presentation hold eventually, by clearing denominators. At one sufficiently late prime lift the values of the basis to algebraic integers at that prime with the given residues, for example by lifting roots of unity and zero. Hensel lifting the simple root gives an algebraic value of the primitive element, since its equation has algebraic coefficients. Evaluate the original variables by the rational functions. They retain their residues.

To see that this solves the entire ideal, one may express each variable as a polynomial in the primitive element with denominators only in the basis, choosing this presentation before taking the prime. Substitution into any equation of the ideal gives zero remainder on division by the monic polynomial over the rational function field. The same division specializes since it uses only the denominators already inverted and rational constants, and the specialization has characteristic zero. This holds simultaneously for all equations. Every node reduces to a member outside the prime field at the chosen prime, hence cannot be rational. In particular all named nodes remain distinct and outside $\{0,1\}$.

Finally embed these algebraic data at two. At every maximal node in the sense of (257), $|2b_x|\ge2$ so $2b_x$ cannot be an integer. Thus all the factors inverted for **that node** in the column elimination are nonzero at every precision. The other weights enter (263) only polynomially at each precision. We therefore recover a simultaneous formal solution at every maximal node. Removing $t^{2b_x+1}$ gives precisely (257) by logarithmic differentiation. This contradicts the obstruction above and rules out the sequence of failures.

The two comparisons now give the assertions at the start, including the field statement by [the free action argument](orbit-lift.md#consequences-for-the-point-field). For example, if $f_0$ is the least irreducible factor degree of [the invariant polynomial](moments.md#one-variable-for-each-geometric-orbit), the same reasoning as in [the interval proof](quarter-det.md) gives $D(p)\ge\min(g+C+1,6f_0)$ in this range of primes.

## Checks

Run `python saddle_reflection.py` with assertions enabled and python-flint. The [exact checks](saddle_reflection.py) compute (247) independently of the Taylor calculation of $c_k$ and check 7,020 coefficients for the involution, (248) and (249), plus 2,916 for (259) and the original pole recursion in (262). [SaddleReflection.lean](SaddleReflection.lean) checks the characteristic-two derivative contradictions, the reciprocal cubic step, the fractional linear identity, the signs at the partner, and inequalities used for contraction and Taylor loss. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/SaddleReflection.lean` from `notes/uniform-fermat/lean`. The series arguments, Gauss continuation, specialization and arithmetic conclusions are manuscript proofs.
