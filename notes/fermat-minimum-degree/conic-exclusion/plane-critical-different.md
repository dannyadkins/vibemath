# The different of each critical field in a moving plane intersection

Let $f,A,B\in\mathbb Z[T,Y]$ have bidegrees at most $(s,r)$, $s,r\ge1$. Set $L=\|f\|_1\|A\|_1\|B\|_1$ using coefficient sums. Let $n\ge1$, and let $(t,y)$ be **one** algebraic point with
$$
 f(t,y)=0,\qquad t^nB(t,y)=A(t,y),\qquad t y A(t,y)B(t,y)\ne0 .
$$
Suppose the two equations have nonzero Jacobian determinant there. Put $K=\mathbb Q(t,y)$. Then the log root discriminant satisfies the explicit bound
$$
 \boxed{\quad \frac{\log|\operatorname{Disc}K|}{[K:\mathbb Q]}
 \le \log((nr+4sr)L)+3s\,h(t)+(3r-2)h(y).\quad}             \tag{1}
$$
This bound applies separately to every simple critical field, including its wild primes. The degree $[K:\mathbb Q]$ and the degree $n$ of the power equation do not multiply either coordinate height. All heights are absolute and logarithmic.

The coefficient of $\log n$ is optimal in this class. Set $f=Y-1$, $A=B=1$, $n=\ell$ prime and take $t$ a primitive $\ell$th root of unity. Both heights vanish and the log root discriminant is $(\ell-2)\log\ell/(\ell-1)$.

For the Fermat application in the torus chart $x=ty$, take $n=p-1$, $A=f_t$ and $B=yf_y-t f_t$. Put $d=\max(s,r)$. The [critical-height calculation](critical-interpolation.md#application-to-all-critical-ratios) bounds $\sum h(t)$ by $O_d(\log(2H))$ over the selected geometric points, and $h(y)$ individually by $O_d(\log(2H)+h(t))$, with $H$ the auxiliary coefficient maximum. In particular every such critical field has log root discriminant $O_d(\log(2pH))$, uniformly in the orbit. Summing (1) gives the critical-field error required in the whole-curve argument. This step uses no conjectural height estimate. The lower estimate for the **Fermat point fields** still uses the supplied number-field inequalities.

## A trace interpolation argument in two coordinates

Work over a complete discrete valuation ring $R$ with fraction field $k$ of characteristic zero. Let $(a_i,b_i)$ represent distinct Galois orbits of integral simultaneous zeros of $F,G\in R[X,Y]$ in an algebraic closure of $k$. Write $E_i=k(a_i,b_i)$, $O_i$ for its valuation ring, and $J_i=(F_XG_Y-F_YG_X)(a_i,b_i)$. Use any finite set of these orbits. If $O_i^\vee=\{z:\operatorname{Tr}_{E_i/k}(zO_i)\subset R\}$, then the image of simultaneous evaluation satisfies
$$
 \prod_i J_i O_i^\vee\ \subseteq\ \operatorname{im}\!\left(R[X,Y]\longrightarrow\prod_i O_i\right)
 \ \subseteq\ \prod_i O_i .                                                    \tag{2}
$$
In particular the local different $\mathfrak D_i$ divides the principal ideal $(J_i)$ whenever $J_i\ne0$. If every $J_i$ is a unit, all these fields are unramified and the **two coordinates together generate the whole product of the local maximal orders**. Thus distinct good critical primes are distinct coordinate-pair centers and their full residue fields occur. For this conclusion one may take only the orbits integral in the chosen local chart.

Here is the interpolation. At $w=(a_i,b_i)$ write $F(X,Y)-F(w)=(X-a_i)U+(Y-b_i)V$ by divided differences, with $U(w)=F_X(w),V(w)=F_Y(w)$. Write $G(X,Y)-G(w)=(X-a_i)S+(Y-b_i)T$. The polynomial $D_i=UT-VS$ has coefficients in $O_i$. Its value at $w$ is $J_i$. At any different simultaneous zero the nonzero coordinate-difference vector annihilates the matrix of divided differences, so $D_i$ vanishes. This also holds for all conjugates after embedding the coefficients. For chosen $z_i\in O_i^\vee$, sum the polynomials obtained by taking coefficientwise traces of $z_i D_i$. All coefficients lie in $R$. At each $w_i$, exactly its own embedding can contribute to the trace sum, because its coordinate pair generates $E_i$. The value is $z_iJ_i$. This proves (2), using $O_i^\vee=\mathfrak D_i^{-1}$. In particular this proof does not charge any index arising from projection onto a single coordinate. The divided-difference determinant is the classical multivariate Bézoutian. [Brazelton, McKean and Pauli](https://arxiv.org/abs/2103.16614)

## Removing poles at every place

For each finite place of $K$ above a rational prime $q$, choose $u=t$ or $t^{-1}$ and $v=y$ or $y^{-1}$ so that both are integral there. Let $i,j\in\{0,1\}$ indicate the two inversions. Multiply all three substituted polynomials by $m=u^{si}v^{rj}$. This gives integral polynomials $F,A',B'$ in $u,v$ with the original degree bounds and coefficient sums. If $t$ was inverted, exchange $A'$ and $B'$ to write the second equation as $U=u^n B'-A'=0$. On the torus these row scalings and changes of coordinates preserve a nonzero Jacobian at a common zero.

Use $\partial=F_v\partial_u-F_u\partial_v$. At the point we have
$$
 uB'\partial U=J,\qquad
 J=nA'B'F_v+uA'\partial B'-uB'\partial A'.
$$
The polynomial identity before restriction has the additional term $U(nB'F_v+u\partial B')$ on the right. The absolute norm of $uB'$ at this place is at most one. By (2) applied to $K_{\mathfrak p}=\mathbb Q_q(u,v)$, the different exponent is at most $v_{\mathfrak p}(J(u,v))$, with the valuation normalized on $K_{\mathfrak p}$. This also treats primes where $uB'$ reduces to zero, provided its characteristic-zero value is nonzero.

The four evaluations belong to one projective height calculation. Write $J_{ij}$ for the value in the chosen chart and $J_{00}$ for the original one. At the common zero the two defining equations scale by $m$ and $m(-t^{-n})^i$ respectively. The determinant of the coordinate change is $(-t^2)^i(-y^2)^j$. The remaining multiplier satisfies $uB'/(tB)=m t^{(n-2)i}$ by $A=t^nB$. Consequently
$$
 J_{ij}=(-1)^j\,t^{-3si}y^{-(3r-2)j}J_{00}.
$$
All four values are nonzero. Sum $v_{\mathfrak p}(J_{ij})\log N\mathfrak p$ over finite places using an integral chart at each, and divide by $[K:\mathbb Q]$. This gives the archimedean mean of $\log|J_{00}|$ plus $3s$ and $3r-2$ times the finite parts of $h(t),h(y)$ respectively, by the product formula. At each archimedean place choose the chart with $|u|,|v|\le1$. There $|J_{ij}|\le(nr+4sr)L$, since each differentiation in a variable costs at most its degree in the coefficient sum. The same transition formula bounds $\log|J_{00}|$ there by $\log((nr+4sr)L)+3s\log^+|t|+(3r-2)\log^+|y|$. This proves (1).

[The number-field proof in Lean](PlaneTrace.lean) derives membership in the actual different for a pair of integral generators by trace interpolation. The changes of chart for poles and the height estimate here remain manuscript arguments.

[Lean proofs of the separator, trace interpolation and Jacobian identity](PlaneBezoutian.lean) · [An exponent-29 section with a compulsory index at seven](../twentynine/quintic-local-fields.md)

## A field using all four charts

Take $f=3ty^2-2$, $n=5$, $A=14$ and $B=33$. Then $y^{10}=176/567$ and $t=2/(3y^2)$. The field has degree ten by Eisenstein at 11 after clearing the denominator by a local unit. The places above $2,3,7,11$ use respectively charts $00,11,01,10$. Their different exponents are $4,4,9,9$ and the raw Jacobian valuations are $12,12,11,11$. At the wild place above 5 both exponents are exactly five. The [maximal-order computation](check_plane_different.gp) verifies the four transition identities and the domination of the different using the two original coordinates.
