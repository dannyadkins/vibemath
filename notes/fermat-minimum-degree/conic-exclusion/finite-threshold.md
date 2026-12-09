# An explicit exceptional range for low-degree Fermat points

The [critical-height proof](critical-cutoff.md) improves the cutoff in this argument to $2^{2^{327690}}$ using the same two supplied hypotheses.

Assume the two all-fields bounds in Alpöge's supplied relative $abc$ statement. The following proof draft gives a single explicit $P_*$ such that for every prime $p\ge P_*$, all closed points of degree at most $p-2$ on $X^p+Y^p+Z^p=0$ lie on $X+Y+Z=0$, and the non-torsion part of that line section is one simple closed point. Consequently the least non-torsion degree is $p-5$ for $p\equiv5\pmod6$ and $p-7$ for $p\equiv1\pmod6$. One may use the integer cutoff $2^{2^{393226}}$. The finite range $11\le p<P_*$ still requires an argument. This bound is much too large for enumeration. The global proof awaits independent review.

The new cutoff improves the original $2^{2^{655370}}$. It uses a single fixed radical slope $6/5$ and a single fixed discriminant slope $2.0001$. Use the slope-one constants at $t=4$ and slope-two constants at $t=9999$. With natural logarithms, define
$$
 B=E_1=2^{49152},\quad C=2^{2^{393216}},\quad E_2=2^{60},
 \quad C_2=2^{(4096\cdot10000)^{864}},\quad s=2+1/10000.
$$
Set
$$
 E=E_1+E_2+100,\quad K=10^{14}(1+B+C+C_2)^2(10^7)^E,\qquad
 P_*=\left\lceil\exp(10^6 E^2+100\log K+100)\right\rceil.
$$
For $p\ge P_*$ we will use $U=K(1+\log p)^E\le p^{1/50}$. Indeed $\log(1+t)\le\sqrt t$ for $t\ge0$ (differentiate), so $E\log(1+\log p)\le(\log p)/1000$ and $\log K\le(\log p)/100$. To bound $P_*$ by the simpler integer above, set $Q_0=2^{393216}$. Then $C=2^{Q_0}$, $C_2<C$ since $40960000<2^{26}$ and $26\cdot864<393216$, and $E<2^{49153}$. Thus $\log_2 K<47+2(2+Q_0)+24E<3Q_0$, and $10^6 E^2<Q_0$. The exponent defining $P_*$ is less than $303Q_0$, and $\exp(303Q_0)<2^{606Q_0}<2^{2^{393226}}$.

## Reduction to degree at most four

Work in $x^p+y^p=1$, write $d=[\mathbb Q(x,y):\mathbb Q]$, $\eta=h([1:x:y])$ and $\Delta=\log|\operatorname{Disc}(\mathbb Q(x,y))|/d$. At any torus point the supplied slope-two bound gives
$$
 p\eta\le s\Delta+4s\eta+T(d),\qquad T(d)=C_2(1+\log d)^{E_2}+\log2.
$$
Indeed $\eta\le h(x)+\log(2)/p$ by the Fermat equation place by place, and the normalized weight of the support of $x,y$ is at most $2h(x)+2h(y)$. We use Theorem 1 of the [degree reductions](../degree-reductions.pdf), which gives $p\mid d$ for a multiplicatively dependent non-torsion point. In the independent case Corollary 1.6 of Amoroso and Viada gives $\eta\ge d^{-1/2}(33600\log(3d))^{-18}$. For $d\le4p$, we thus have $1/\eta\le\sqrt p\,U\le p^{0.52}$. [Amoroso–Viada](https://doi.org/10.4171/CMH/256)

If monomials through degree $J$ span the point field, the embedding determinant on $d$ independent monomials gives $\Delta\le2J\eta+\log d$, including nonintegral coordinates by the fractional ideal argument below. One can always take $J=d-1$, since a failure of the monomial spans to grow makes them stable under multiplication by both generators. Now $s\log(4p)+T(4p)\le U$. Hence every non-torsion point with $d\le4p$ has $d\ge p/5$: in rank two, $p\le2s(d+1)+p^{0.54}$, and in rank one use divisibility.

Take a hypothetical off-line non-torsion point with $d\le p-2$. The cusp and torsion cases are accounted for below. Let $e$ be the smallest degree of a rational plane equation through it. Such an equation $F$ is rationally irreducible by transitivity, and $e\le\lceil\sqrt{2d}\rceil$ by dimension count. Put $k_0=\lceil d/e\rceil+e$. The dimension of degree-$k_0$ forms modulo $F$ is $e(k_0+1)-e(e-1)/2>d$. Thus an independent equation of degree $k_0$ vanishes on the orbit. The two equations have no common geometric component by rational irreducibility. The Koszul resolution of their complete intersection shows that forms of degree $e+k_0-2$ restrict onto all sections of that finite scheme. Restrict further to the orbit and trivialize by the nonzero last coordinate. This gives $J\le d/e+2e$. The point has rank two because $d<p$. Therefore
$$
 p\le 2s(d/e+2e)+4s+p^{0.54}.
$$
If $e\ge5$, the right side is at most $2sp/5+4s(\sqrt{2p}+1)+4s+p^{0.54}<p$ for $p\ge P_*$. It suffices to study $1\le e\le4$.

## The field discriminant and height of an intersection orbit

Use a primitive integral $F$ and write $m=m(F(x,y,1))$ for logarithmic Mahler measure. For a degree-$d$ closed affine point of $F=0$ with $d\ge p/5$, the bounds needed here are
$$
 \Delta\le(2d/e+16)\eta-(d/e^2-4)m+2\log(d+10),\qquad
 \sum_i d_i\eta_i\le pm+e\log3. \tag{1}
$$
The sum, over non-torsion intersections with the Fermat curve, includes multiplicities. The second assertion is the arithmetic Bézout height inequality for a hypersurface intersection: the Fermat equation has sup norm at most three on the unit torus. [D’Andrea–Krick–Sombra, Theorem 2.58](https://doi.org/10.24033/asens.2196) · [Companion determinant argument](../asymptotic/fermat-asymptotic.pdf)

For the first assertion put $j=\lfloor(d-1)/e\rfloor$. Bézout gives the full integral kernel on the monomials of degree $\le j$: it has the basis of the $L=\binom{j-e+2}{2}$ monomial multiples of $F$, by primitivity. Enlarge the list by independent monomials up to degree $J\le d/e+2e$ as above until the image has rank $d$. The added coordinates vanish in every relation. The kernel covolume is at least $\exp(Lm)$ by Gram–Schmidt in lexicographic monomial order. Each residual is $FQ$ with lex-leading coefficient one in $Q$; Jensen and Parseval bound its coefficient norm below by $\exp(m)$. For the real embedding matrix $A$ (complex pairs scaled by $\sqrt 2$), the image covolume is $\sqrt{\det(AA^*)}$ divided by this kernel covolume, using an integral completion of a basis of the primitive kernel. The image sits in the fractional ideal generated by the monomial values. Its covolume is at least the square root of the field discriminant times the ideal norm. Hadamard on $A$ and the finite contributions to $J\eta$ bound $\Delta$ by $2J\eta-2Lm/d+\log(d+L)$. Now $2L/d\ge d/e^2-4$, $d+L\le(d+10)^2$ and $e\le4$, giving (1).

The [Lean determinant identity](EmbeddingGram.lean) makes the lattice index in this step explicit. Let $K$ have columns an integral basis of the relations and let $B$ complete $K$ to a unimodular matrix. Then
$$
\det(AA^t)\det[K,B]^2=\det(AB)^2\det(K^tK).
$$
If $I$ is the fractional ideal generated by the monomial coordinates, $|\det(AB)|=[I:\operatorname{im}]N(I)\sqrt{|\operatorname{Disc} L|}$ for the point field $L$, using the scaled real embedding. Hadamard applies to the complex embedding rows, indexed by all embeddings. A unitary change of rows converts conjugate pairs into scaled real and imaginary parts and preserves the Gram determinant. At finite places every monomial has degree at most $J$, so $-\log N(I)\le dJ\eta_{\rm fin}$ with normalized height. For example in $L=\mathbb Q(\sqrt5)$ take the three monomials $1,x,y$ with $x=\sqrt5/2$, $y=2x$. Then $I=\tfrac12\mathcal O_L$ since $(2,\sqrt5)=\mathcal O_L$. The lattice generated by $1,x$ has index four in $I$. Here $|\det(AB)|=\sqrt5$, the primitive relation $(0,-2,1)$ has squared length five and $\det(AA^t)=25$. This example exhibits both the fractional ideal and a proper image lattice.

For the curve of the hypothetical point, (1) and the independent-point height bound imply $pm\ge (p/5)p^{-0.52}-4\log3\ge p^{0.46}$. In particular $m\ge p^{-0.54}$. We also apply the argument to the distinguished line on its own. Its $m>1/4$ by the [degree-two Mahler gap](README.md#one-sample-prime-for-the-fermat-argument). The following estimates work in both cases.

A nonstandard torus torsion point has degree at least $2(p-1)$: its $p$th powers are the two primitive sixth roots of unity, and some coordinate has order $6p$. Such a point is excluded by the first bound (1) with $\eta=0$ because $d m\ge p^{0.46}$ and $d\le4p$. On a coordinate axis the cusps of degree $p-1$ are excluded by Bézout since $e\le4$. Each of the three rational cusps has contact at most $e$ with the auxiliary curve, unless its Fermat tangent is a component: the Fermat branch agrees with that line to order $p$. The tangent itself is a rational line containing only the cusp in the intersection, so cannot be the auxiliary curve in question. The two standard torsion points have contact at most 119 each, by the monomial Wronskian in the [asymptotic proof](../asymptotic/fermat-asymptotic.pdf): for $N=\binom{e+2}{2}\le15$ its order on the torus is at most $\binom N2$, so contact is at most $\binom N2+N-1$. Thus the non-torsion geometric degree is between $ep-250$ and $ep$.

For each non-torsion orbit let
$$
 z_i=2d_i/(ep),\qquad v_i=e\eta_i/(2m).
$$
Then $2-500/p\le\sum z_i\le2$ and $\sum z_i v_i\le1+e\log3/(pm)<1.00001$. All $d_i\ge p/5$. By (1), $v_i\ge1/8$: it suffices that $d_i/(2e^2)\ge4+4/e+2\log(4p+10)/m$, which follows from $e\le4$, $m\ge p^{-0.54}$ and $2\log(4p+10)\le U$. Combining (1) with slope-two $abc$ gives
$$
 (s z_i-1+20s/p)v_i\ge s z_i/4-10^{-6}. \tag{2}
$$
Indeed the error before dividing by $pm$ is bounded by $(e/2)(4s m+2s\log(4p+10)+T(4p))$. Here $2s\log(4p+10)+T(4p)\le U$ and $pm\ge p^{0.46}$. The factor $20s/p$ includes the $4s\eta_i$ in $abc$.

The elementary numerical implications of (2) are in [FiniteConic.lean](FiniteConic.lean). Put $k=2.0002$, $c=0.49999$. First $z_i>0.49$ and $(kz_i-1)v_i\ge cz_i$. In particular $kz_i-1>0$ and
$$
 z_i v_i\ge\frac{cz_i^2}{kz_i-1}>0.4998.
$$
The last bound follows by completing the square. When $z_i\ge1.06$ or $z_i\le2/3$, the right side exceeds $0.501$. There are at most two orbits counted with multiplicity. If there are two, each satisfies $2/3<z_i<1.06$. If $e=3$ or $4$, a degree below $p$ would give $z_i\le2/3$, while a single orbit has degree at least $ep-250>p$. This excludes both auxiliary degrees.

For $e=1,2$ and two orbits, the sum $\mathcal D$ of the log field discriminants over distinct non-torsion closed points satisfies
$$
 \mathcal D/(p^2m)<0.503. \tag{3}
$$
In fact summing (1), with multiplicities for an upper bound, gives $\sum z_i(z_i v_i)-\sum z_i^2/4$ plus at most $16\sum z_iv_i/p+4e/p+2e\log(4p+10)/(pm)<0.001$. Write $u_i=z_iv_i$. Each $u_i>0.4998$. Subtract this common floor before using $z_i<1.06$ on the excess. Since $1.999<\sum z_i\le2$ and $\sum u_i<1.00001$,
$$
\sum z_i u_i \le 0.4998\cdot2+1.06(1.00001-2\cdot0.4998).
$$
Also $\sum z_i^2\ge1.999^2/2$. Substitution with the preceding error gives (3). This use of the individual height budgets permits the coarser radical slope $6/5$ in both of the lower estimates.

## Good critical disks and the maximal order

We prove a conflicting bound for $e=1,2$. If a geometric component of the rationally irreducible auxiliary curve is a line through a coordinate vertex, all conjugates pass through that vertex. After permuting projective coordinates a nonzero coordinate $x$ has degree at most two. In a field of degree $d<p$ the binomial $Y^p-(1-x^p)$ must be reducible over $\mathbb Q(x)$, so it has a root there by the prime-exponent binomial criterion. This produces a non-torsion point of degree at most two, contrary to $d\ge p/5$ for such points. The distinguished line has no such component. We can thus use the open locus and section counts of the [conic manuscript](fermat-conics.pdf). For a line with all coefficients nonzero the same proof applies: its gradient ratio is a nonzero constant and $x/y$ varies. Hereafter $m>1/4$ by the degree-two gap and positivity already proved.

Write $f=F(x,y,1)$, $n=p-1$, $A=f_x$, $B'=f_y$, $R=xA+yB'$, $r=A/B'$, $t=x/y$, $V=t^n/r$, $w=x^p+y^p$ and
$$
 S=nRAB'-xy((B')^2 f_{xx}-2AB'f_{xy}+A^2 f_{yy}).
$$
Work where $xyAB'RS\ne0$. The geometric critical set $\mathcal C$ is cut out by $V=1$, hence has at most $2p$ points. The slice set $\mathcal B$ uses $y^M=1$, $M=100003$, discarding the bad fibers by the same [finite specialization estimate](README.md#one-sample-prime-for-the-fermat-argument). If $H$ is the maximum integral coefficient of $F$, then $H\le4e^m$, $|\mathcal B|\le2M$ and $\sum_{P\in\mathcal B}h(x_P)\ge Mm-122\log(13H)$. These upper bounds on degrees, discarded fibers and local coefficient norms also apply to linear $f$.

At a point, discard primes over $6pM$ and those where any of $x,y,A,B',R,S$ is a nonunit. At a good geometric reduction of a critical point, its coordinates lift uniquely over the unramified extension of residue degree $b$ generated by the reduced coordinates. Indeed the implicit conic chart uses $B'$ a unit, and the tangential logarithmic derivative of $V$, with tangent $B'\partial_x-A\partial_y$, is $S/(xyAB')$, a unit. The critical lift is therefore étale over the prime, including when other branches of the model have bad reduction.

Let $Q$ denote that lift, write $T=x-x_Q$, and suppose $a=v_q(w(Q)-1)$ is finite and positive. The smooth chart gives $y\in\mathcal O[[T]]$ over this unramified ring. Since $dw/dT=p y^n r(V-1)$, its zero is simple and
$$
 w(T)-1=w(Q)-1+T^2 u(T),\qquad u(0)\in\mathcal O^\times.
$$
For odd $q$, $u(T)/u(0)$ has a square root in $1+T\mathcal O[[T]]$ by coefficient recursion. The change $T\mapsto Z=T\sqrt{u(T)/u(0)}$ has an integral compositional inverse. The two local roots therefore satisfy $Z^2=(1-w(Q))/u(0)$. For odd $a$ the resulting field is tamely ramified quadratic, by removing the even power of the uniformizer. For even $a$ the roots are unramified, by Hensel on the unit. In the odd case the two roots form one local factor. The field generated by the actual point coordinates over $\mathbb Q_q$ contains the unramified base since its residues generate the degree-$b$ field; it then contains $Z$ by the convergent coordinate change. Thus its ramification index is exactly two and its residue degree exactly $b$. Its contribution to the field discriminant is $b\log q$ by the tame different formula. Distinct Frobenius orbits of counted residues give distinct places of the corresponding global closed points. The points are non-torsion since all torus torsion coordinates lie in $\mu_{6p}$ and $q\nmid6p$. [Local different and discriminant](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf)

There is a shorter proof of the precise lower bound used in (4), which counts only $a=1$. Over the unramified local ring of the residue point, the series $w(T)-1$ has reduction of order two, and its constant term lies in the maximal ideal but outside its square. Weierstrass preparation gives a monic distinguished quadratic times a unit. Its constant coefficient is the original constant coefficient divided by a unit, so the quadratic is Eisenstein. Its root generates a totally ramified degree-two extension of the unramified base. This argument also works with reduction order $r>0$, giving an Eisenstein polynomial of degree $r$. Lean proves the prepared polynomial has exactly the reduction order as degree, is Eisenstein, and is irreducible. [Local Lean theorem](CriticalDisk.lean)

Here are the indices in the global sum. Fix a rational prime $q$ and a single closed critical point with field $K$. At a good place $v$ of $K$ the unique critical lift over the unramified field of the residue coordinates shows that $K_v$ equals this unramified field. Indeed $K_v$ is generated by the critical coordinates, and its residue field contains the field generated by their reductions. Write $b_v$ for this common residue degree. The normalized radical contributes $b_v\log q/[K:\mathbb Q]$. Summing over the $[K:\mathbb Q]$ geometric critical points gives $b_v\log q$ for this one place. There is exactly one Frobenius orbit of reduced coordinate pairs for this place. If two good critical places gave the same orbit, conjugating their residues to the same geometric pair and applying uniqueness of the critical lift would identify the places.

The two roots in such a degree-$b_v$ disk generate one local field over the unramified base. The original Fermat coordinates generate that field over $\mathbb Q_q$ as well. Their reductions contain the degree-$b_v$ field and hence their local field contains the unique unramified extension of that degree. Over it the smooth chart recovers $T=x-x_Q$, and the Eisenstein quadratic has degree two. Thus the disk specifies a place $P$ of a non-torsion closed intersection point with $e_P=2$ and $f_P=b_v$. One global place has one Frobenius orbit of coordinate reductions, so two distinct disk orbits select distinct places, even if they select the same global closed point. For each point field $L$ and any finite set of its distinct selected primes above $q$, one has
$$
q^{\sum_P f_P(e_P-1)}\mid |\operatorname{Disc} L|.
$$
Indeed $P^{e_P-1}$ divides the different, the selected prime powers are pairwise coprime, and the norm of the different is the absolute field discriminant. Lean checks this divisibility for arbitrary number fields and finite sets of places. Summing its logarithm over the point fields and rational primes gives the claimed lower bound for $\mathcal D$. This route uses only the first-valuation disks in (4). The smooth chart, coordinate identifications and passage from disk orbits to places are the preceding manuscript arguments. [Global Lean theorem](FieldDiscriminant.lean) · [Different and discriminant after completion](https://math.mit.edu/classes/18.785/2019fa/LectureNotes12.pdf)

One can also obtain the required lower bound without computing the full completed extension. If a prepared polynomial of order $r$ is Eisenstein, write its root equation as $t^r=q(u+t b)$ with $u$ a unit and $b$ integral in the completed point ring. Here $t$ is nonzero and in its maximal ideal, so the parenthesis is a unit. Normalized valuation gives $v_P(q)=r v_P(t)$. The localization at the original prime and its completion give the same valuation on the original elements because the localization's uniformizer remains a uniformizer in the completion. Hence $r$ divides the original ramification index. At $r=2$, the residue coordinates also give $f_P\ge b_v$. Together these two inequalities already give $f_P(e_P-1)\ge b_v$, exactly the contribution used above. Lean checks the valuation and ramification implication with an arbitrary uniformizer-preserving map of discrete valuation rings. The chart supplies its root equation and the correspondence with Frobenius orbits. [Lean proof of divisibility of the ramification index](RootRamification.lean)

### Counting critical embeddings without constructing a Hensel lift

There is also a direct injection on the very embeddings that occur in the normalized radical. This makes the critical-side multiplicity check independent of a choice of residue representatives.

At a fixed $q\nmid2p$ put $g=x^n B'-y^n A$ and $D=B'g_x-Ag_y$. At $g=0$ direct differentiation gives
$$
                  xyAB'D=x^n B'S .
$$
In particular $D$ is a unit at every good center. For two integral solutions of $(f,g)=0$ in a common local overring with the same coordinate residues, write each difference of polynomial values as a linear combination of the two coordinate differences. The matrix of divided differences reduces to the Jacobian matrix. Its determinant is a unit because its residue is $-D$, so the two solutions coincide. [Lean proof for arbitrary plane polynomial systems](CriticalResidues.lean) · [Fermat critical Jacobian identity](ConicIdentities.lean)

Indeed let $v$ be a good place of a closed critical point with field $K$. Take a common finite normal extension of $\mathbb Q_q$ containing every conjugate of $K_v$, and work in its integer ring. Let $b$ be the degree over $\mathbb F_q$ of the two residue coordinates together. The $[K_v:\mathbb Q_q]$ embeddings give distinct coordinate pairs because those coordinates generate $K_v$. Reduction is injective on those pairs by the preceding argument. Their residues belong to a single orbit of size $b$. Since $b\le f_v\le e_v f_v=[K_v:\mathbb Q_q]$, all inequalities are equalities. In particular $e_v=1$, $f_v=b$, and *every* geometric residue in that orbit occurs. The same injection across all closed critical points shows disjointness: equality of both lifted coordinates identifies the geometric point and the induced place. Thus summing the normalized logarithmic weight over all geometric critical points assigns exactly $b\log q$ to this orbit.

In the smooth chart write $y=y_0+lT+v_2T^2+\cdots$, with $T=x-x_0$, over its residue field. Then $A+B'l=0$ and $2B'v_2+f_{xx}+2f_{xy}l+f_{yy}l^2=0$. The coefficient of $T^2$ in the Fermat section is $pD/(2(B')^2)$, a unit by the same test. Lean checks this identity from the two chart coefficient equations. At a first-valuation critical point the preceding local ring and maximal-order argument therefore assigns at least $b\log q$ to a distinct point-field place. This proves the direction and weighting of $\sum_Q J_Q\le\mathcal D$ used in (4). The geometric interpretation of completions, the smooth chart and the arithmetic height estimates are manuscript arguments. [Local ring proof](IntersectionLocalRing.lean) · [Point-field discriminant proof](FieldDiscriminant.lean)

### The local ring of the point itself

There is a direct proof for every disk counted by the first-valuation test. Let $B$ be the local ring of the integral auxiliary curve model at a smooth closed point $z$ of the special fiber over $q$. Thus $B$ is a Noetherian local domain, $q$ is prime in $B$, and $B/qB$ is a discrete valuation ring. Lift a parameter to $t\in B$, so the maximal ideal is $(q,t)$. Suppose the section $h$ has finite contact order $r\ge2$ modulo $q$. Then $h=qc+t^r b$ for some $c\in B$ and a unit $b$. Evaluate at any lift through $z$ over the unramified ring with residue field $\kappa(z)$. Its $t$ is divisible by $q$, so $h\bmod q^2$ detects whether $c$ is a unit independently of the lift. At a counted disk it is a unit. This gives $(h)=(q-a t^r)$ for a unit $a$.

In $R=B/(h)$ the maximal ideal is generated by $t$. Multiplication by $q$ is injective there. If $qz'=hv$ in $B$, primality gives $q\mid v$ since $q\nmid h$, and cancellation gives $z'\in(h)$. Hence $t$ is also a nonzero divisor and no power of it vanishes. Krull intersection implies each nonzero element of $R$ is a unit times a power of $t$. Thus $R$ itself is a DVR, with $v_R(q)=r$ and residue field $\kappa(z)$. Lean checks the two ring-theoretic implications, including extraction of the unit $c$ from the test map. [IntersectionLocalRing.lean](IntersectionLocalRing.lean)

Let $A$ be the integer affine coordinate ring of the intersection and let $R=A_{\mathfrak m}$ be the preceding local ring. The kernel $J$ of $A\to R$ is the least prime contained in $\mathfrak m$. Indeed every element of $J$ is annihilated by some element outside $\mathfrak m$. Every element of $L=\operatorname{Frac}R$ is a ratio of images of two chart functions, by clearing a common localization denominator. Hence $L=\operatorname{Frac}(A/J)$. It is a number field: $q$ survives in the DVR and all integers prime to $q$ are units there, while the generic intersection is zero-dimensional by Bézout. Thus $J$ specifies a closed Fermat point and $L$ is its coordinate field.

The integrally closed ring $R$ contains $\mathcal O_L$. If $P$ is the contraction of its maximal ideal, then $R=(\mathcal O_L)_P$. In fact each element of $L$ or its inverse has a presentation $n/d$ with $n,d\in\mathcal O_L$ and $d\notin P$. For an element of $R$ the inverse presentation gives $xn=d$, making $n$ a unit of $R$, so $x=d/n$ also has an allowed denominator. This identifies the residue field with $\mathcal O_L/P$ and the contact order with the ramification index. On the fixed affine component the center of $P$ consists precisely of the chart functions of positive $P$-valuation. Distinct centers therefore select distinct primes within that field. Components with isomorphic abstract fields retain separate labels. Applying the different bound within each component gives at least $[\kappa(z):\mathbb F_q](r-1)\log q$ per center. The local contribution equals this value for tame $r$.

Lean checks the kernel and fraction-field statements in `chart_generic_prime` and `chart_point_field`. The theorem `chart_contacts_dvd` constructs the actual primes, proves they are distinct from the distinct chart centers, and proves the product of residue cardinalities to the powers $r-1$ divides the absolute number-field discriminant. Its hypotheses are the local DVRs, their valuations of the rational primes, compatible coordinate maps to their common fraction field, and distinct centers. The smooth-chart and Hensel arguments producing the input contacts, the Bézout finiteness assertion and the global height estimates remain manuscript arguments. [FieldDiscriminant.lean](FieldDiscriminant.lean)

The verifier below varies the first lift through all 49 digits in the quadratic residue field at seven. It also tests $(x^2-x-1)^r-7$ at $r=3,7$. Each has one place of residue degree two and ramification index $r$. The observed field-discriminant valuations are four and twenty-six, respectively, including the excess different in the wild example.

For example take $p=11$, $q=7$ and $y=x^2+bx+c$. Each entry below comes from an irreducible degree-22 intersection polynomial. The unique repeated residue factor is $x^2-x-1$ over $\mathbb F_7$. PARI computes the field-discriminant valuation by constructing the maximal order locally at seven.

| $(b,c)$ | Critical-value valuation | Polynomial-discriminant valuation | Field-discriminant valuation |
|---|---:|---:|---:|
| $(3,5)$ | 1 | 2 | 2 |
| $(31,40)$ | 2 | 4 | 0 |
| $(80,285)$ | 3 | 6 | 2 |

There is also an example with three places of one global closed point above the same prime. On $y=x^2$ at $p=11$ the section has irreducible equation $x^{22}+x^{11}-1=0$. Modulo five it has three double factors of degrees $1,5,5$. Its maximal order at five has exactly three places with $(e,f)=(2,1),(2,5),(2,5)$. Their contributions sum to the observed field-discriminant valuation $11$.

Run `gp -fq check_field_disks.gp` to reproduce the quadratic-residue Hensel lifts and the two discriminants. [PARI verifier](check_field_disks.gp)

## A finite lower discriminant bound

Write $a_0=5/6$, $b_0=2/3$, $L=\log(100H)$, $G=52L+3\log p+\log(6M)$, and put
$$
 \Gamma_P=B(2L+\log(2M))+C(1+\log(2M))^{E_1},\quad
 \Gamma_Q=B(16L+\log(4p))+C(1+\log(2p))^{E_1}.
$$
These bound the two error terms combined in slope-one $abc$ at a slice and a critical point, respectively. At a slice $h(x)\le\log(9H)$ by the univariate root bound, $h(y)=0$, the degree is at most $2M$ and the extension over $\mathbb Q(y)$ has degree at most two. At a critical point the nonzero polynomial $f(tY,Y)$ gives $h(y)\le 2h(t)+\log(6H)$ by bounding its local Mahler measures. It is a nonzero polynomial because radial line components were excluded. Also $h([1:x:y])\le h(y)+h(t)$ and $n h(t)=h(r)\le h([1:x:y])+\log(4H)$. Hence $h(t)\le2L/(n-3)$ and $h([1:x:y])\le2L$. The degree over $\mathbb Q(t)$ is at most two; the absolute degree is at most $2p$. Apply the relative generator inequality $\Delta_{k(\alpha)}\le\Delta_k+2([k(\alpha):k]-1)h(\alpha)+\log[k(\alpha):k]$ along the two towers. For the slice, the cyclotomic root discriminant has logarithm at most $\log M$. For the critical point, $2(2p-1)h(t)+2h(y)\le16L$ for $p\ge11$. This proves the claimed bounds. [Silverman, Theorem 2](https://doi.org/10.1215/S0012-7094-84-05118-4)

At either type of point the discarded prime weight is at most $G$, normalized by the degree of the point field. For a nonzero element its nonunit support weighs at most twice its height. Write $h_0=h([1:x:y])\le2L$. The sum of the heights of $x,y$ is at most $4L$, the two partials have height at most $3L$ each, $h(R)\le5L$ and $h(S)\le11L+\log p$. For the last bound, $S$ has degree at most four and coefficient one-norm at most $256p H^3$ by its displayed formula. Adding the primes over $6pM$ gives $G$. In particular the support of $V$ is discarded, as is the support of $w=y^nR/B'$ at any critical point.

Set $A_P=2a_0 L+a_0\Gamma_P+G$ and $A_Q=5b_0 L+2a_0\Gamma_Q+2G+\log 2$. At a slice point $P$ with $V(P)\ne1$, the good primes with $V(P)\equiv1$ have weight at least $a_0 n h(x_P)-A_P$. This is slope-one $abc$ since $h(V)\ge n h(x_P)-2L$. At $V(P)=1$ this lower bound is nonpositive, and we assign weight zero. At each counted residue, both the slice lift ($f_x$ a unit, $q\nmid M$) and the critical lift are unique over the unramified ring. The critical lift $Q$ has $y_Q^M\equiv1$ and $y_Q^M\ne1$ in characteristic zero: equality would identify it with the slice lift, contrary to $V(P)\ne1$. Over all embeddings, a residue of degree $b$ gives $b$ geometric disks, each counted once per rational prime with weight $\log q$. Bounding the resulting valuations of $y_Q^M-1$ by the product formula gives
$$
 M\sum_Q h(y_Q)+2p\log2\ \ge\ a_0 n\sum_P h(x_P)-2M A_P .
$$

At each $Q$ let $J_Q$ be the normalized good weight of places with $v(w-1)=1$, taking it zero when $w=1$. If $w\ne1$, the weight of good positive valuations is at least $a_0(h(w)-\Gamma_Q)-G$ by $abc$. The single-valuation weight is at least twice this minus the multiplicity-weighted total, at most $h(w)+\log2$ for that total. Here $h(w)\ge n h(y_Q)-5L$ since $h(R/B')\le2h_0+\log(10H)$. Thus $J_Q\ge b_0 n h(y_Q)-A_Q$, including when $w=1$. The local discriminant proof gives $\mathcal D\ge\sum_Q J_Q$, summing over geometric points so that the normalizations cancel. Combining the two comparisons proves
$$
 \mathcal D\ \ge\ a_0b_0 n^2\left(m-\frac{122\log(13H)}{M}\right)
 -2b_0 n A_P-\frac{2b_0pn\log2}{M}-2p A_Q. \tag{4}
$$

Since $m>1/4$, $L\le25m$, and $\log(13H)<17m$. Directly $A_P/m,A_Q/m\le U$: for instance $G/m\le1300+12\log p+4\log(6M)$, $\Gamma_P/m\le B(50+4\log(2M))+4C(1+\log(2M))^{E_1}$, and $\Gamma_Q/m\le B(400+4\log(4p))+4C(1+\log(2p))^{E_1}$. Thus $A_P,A_Q\le10^{-6}pm$. The height term in parentheses in (4) is at least $(1-21/1000)m$ since $122\cdot17/100003<21/1000$. With $n/p\ge0.999999$, (4) gives $\mathcal D/(p^2m)>0.54$. This contradicts (3) whenever there are two non-torsion orbits counted with multiplicity. The degree-$e$ intersection therefore has a single simple non-torsion orbit in the cases at hand.

For a conic this orbit has degree at least $2p-250>p$. For a rational line with all three homogeneous coefficients nonzero, distinct from the distinguished line, there is at most one of the three rational cusps, and its intersection is simple. The line contains neither point of the standard torsion pair: a rational line through the pair is the distinguished line. Thus its single residual orbit has degree at least $p-1$. This rules out the hypothetical off-line torus point. Rational cusps are on the distinguished line; the other cusps have degree $p-1$. Finally the distinguished line has three simple cusps and the two primitive-sixth-root points, each with multiplicity one for $p\equiv5\pmod6$ and two for $p\equiv1\pmod6$, by differentiating $X^p+(1-X)^p-1$. Subtracting these multiplicities gives the asserted minimum.

If one additionally assumes the supplied hyperbolic height algorithm, the remaining exceptional set can in principle be listed by a terminating calculation. Loop over the primes below the explicit bound, and use the fixed-exponent symmetric-power height procedure in the [degree-reduction note](../degree-reductions.pdf) to compute each minimum and compare it with the predicted value. This implication establishes termination; the list of exceptions has yet to be determined.

The argument uses the supplied $abc$ inequalities as hypotheses. Lean checks the finite-orbit inequalities, the local preparation criterion and the discriminant contributions from distinct chart centers under the local ring hypotheses. Applying the smooth charts to the Fermat intersection and proving the global height estimates remain manuscript arguments pending independent review.
