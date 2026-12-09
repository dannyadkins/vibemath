# A smaller explicit Fermat threshold from critical heights

Assume the two supplied all-fields height inequalities. The [finite-threshold argument](finite-threshold.md) can use
$$
                              p\ \ge\ 2^{\,2^{327690}}
$$
in place of $2^{2^{393226}}$. Throughout this range the conditional proof gives $D(p)=p-5$ for $p\equiv5\bmod6$ and $D(p)=p-7$ for $p\equiv1\bmod6$. This is a proof draft. The point of the improvement is that the near-one inequality is needed only at the critical values, at slope $5/4$. The remaining prime interval is still impractical to enumerate.

## An explicit error for lines and conics

For the critical section in the [height theorem](critical-height.md), if $e\le2$, $n=p-1$, $p\ge2^{2048}$, and $L=\log(2pH)$, then
$$
                        \sum_{Q\in\mathcal C}h(y_Q)\ \ge\
                        n m(f)-2^{2100}L.                                 \tag{1}
$$
Here are bounds for the constants in that proof. Use $A_0=2^{1024}$. The number of control polynomials may be taken at most 50. Their degrees are at most $A_0$ and the log coefficient $\ell^1$ norms of the controls and their polynomial relations are at most $A_0L$.

To verify the bounds explicitly, write $v=-f_y/f_x$ and
$$
 d_1=n v/x+(f_{xy}v+f_{yy})/f_y,\qquad
 d_2=n/Y+(f_{xx}v+f_{xy})/f_x .
$$
The two rows of the inverse matrix are $(d_2,-1)/(d_2-d_1)$ and $(-d_1,1)/(d_2-d_1)$. For each of $x,Y,f_x,f_y,xf_x+Yf_y,d_2-d_1$ and their inverses, and for the four inverse entries, take the leading coefficient of its relation as in the height theorem. Include $a,Y,\Delta$ separately. The monic discriminant $\Delta$ is one for $X$-degree one, and $a_1^2-4a_2a_0$ for degree two. Start the rational expressions with $x,Y,n$, the first and second partials of $f$, and integer constants of absolute value at most two. Numerator and denominator degrees are at most two, their log $\ell^1$ norms at most $5L$. Each addition, multiplication, subtraction or division increases the larger bound for degree and log norm divided by $L$ by a factor at most four. The displayed expressions require fewer than forty successive operations even with reciprocation. Thus $2^{100}$ bounds both quantities. The fixed-size eliminant for a relation has Sylvester matrix size at most $2^{101}$, entries of degree at most $2^{101}$ and log norm at most $2^{101}L$, now including its extra indeterminate. The determinant expansion bounds degree and log norm divided by $L$ by $2^{204}<A_0$. These bounds apply to all its coefficients as polynomials in $Y$.

At the finite places the inverse matrix and one application of the derivative estimate cost at most $4b_q$ in the logarithm on each branch. Removing the factor $f_x$ or $f_y$ costs at most another $b_q$. There are at most two branches and at most two extra powers of $a$. The total loss from polynomial content is at most $600 A_0L$.

On the complex circle the critical resultant has degree at most $5p$ by the Sylvester bidegree bound. Removing disks of radius $2\delta$, with $\delta=(2p)^{-3}$, about these roots and the control roots removes normalized arc length $\sigma\le20/p^2$. Indeed there are at most $5p+50A_0\le6p$ roots and each disk cuts normalized arc length at most $2\delta$ for these radii. On the remaining $\delta$-disks the absolute values of the leading coefficients of the relations are at least $\delta^{A_0}$ and their other coefficients at most $\exp(2A_0L)$. The ordinary root bound gives $\log^+|z|\le K=10 A_0L$ for every controlled function; this includes reciprocals where specified. The two-term section has $\log|h|\le4pK$ there. At the center, its summands satisfy
$$
 e^{-K}\le\max |h_i|\le
 2 e^K |h|\big(1+2\delta^{-1}(4pK+\log^-|h|)\big)
$$
by the first logarithmic derivative bound. For $v=\log^-|h|>0$ this gives $e^{v/2}\le 20 e^{2K}\delta^{-1}(1+4pK)$, using $(1+v)e^{-v/2}\le2$. In particular $v\le10K$. Substitution gives $\max |h_i|\le e^{4K}|h|$, since $p\ge2^{2048}$. The lower error for the log of the resultant on the retained arcs is thus at most $12K$ compared with $n m_X(f(X,y))$. On the discarded arcs use $m_X(f(X,y))\le\log(6H)$ and $\int_E\log^-|y-\alpha|\le\sigma(1+\log(2/\sigma))$ in normalized measure. The missing lower estimate costs at most $1000L$ after integration, including all roots of $R$. These constants only bound the lower direction needed here.

At any exceptional $\beta\ne0$, each controlled function has pole order at most $A_0$ in the normalization $v(Y-\beta)=1$. From the inverse matrix and one derivative, the upper valuation error is at most $2A_0+1$ per branch relative to $n\min(0,v(x))$, after accounting for $f_x,f_y$. There are at most two branches and $v(a)\le2$. The multiplicity of $\beta$ in $R$ is at most $10A_0$. The sum of the absolute heights of all distinct roots of all control polynomials is at most $50A_0L$. Discarding those roots therefore costs at most $500A_0^2L$. The sum of all the indicated errors is below $2^{2100}L$, proving (1).

## Propagation through the finite reductions

Use the earlier proof's parameters $E,K_0,P_*,U$, writing $K_0$ for its constant named $K$. Replace only its slope-one constants by the supplied constants at $t=3$,
$$
                   B=E_1=2^{40960},\qquad C=2^{2^{327680}}.
$$
Use the same slope-two input with $t=9999$. Explicitly $E=E_1+E_2+100$, $K_0=10^{14}(1+B+C+C_2)^2(10^7)^E$ and $P_*=\lceil\exp(10^6E^2+100\log K_0+100)\rceil$. For $p\ge P_*$ one still has $U=K_0(1+\log p)^E\le p^{1/50}$. In bounding $P_*$ put $Q_0=2^{327680}$. One has $C_2<C$, $E<2^{40961}$, $\log_2 K_0<3Q_0$ and $10^6 E^2<Q_0$. As in the earlier calculation, $P_*<2^{2^{327690}}$.

The reduction to auxiliary degree at most four, the exclusion of degrees three and four, and the two-orbit upper bound $\mathcal D/(p^2m)<0.503$ use the slope-two estimate and the error bound $U$. Their inequalities therefore hold with these parameters. In the remaining degree-one and degree-two cases the earlier reduction gives $m>1/4$, $H\le4e^m$. In particular $2^{2100}\log(2pH)/m\le U\le10^{-6}p$. Keep its bad primes, including those over the old sample order if desired. For the critical-value estimate set $a_0=4/5$, $b_0=2a_0-1=3/5$. The same definitions of $G,\Gamma_Q,A_Q$ with these coefficients give $A_Q/m\le U$, since $a_0,b_0$ have decreased and the displayed domination by $K_0$ uses the substituted $B,C,E_1$. At most $2p$ critical points contribute. The local discriminant inequality and (1) now give
$$
 \frac{\mathcal D}{p^2m}\ \ge\
 \frac35\,\frac np\left(\frac np-10^{-6}\right)-2\cdot10^{-6}>0.59 .
$$
The [Lean inequality](FiniteConic.lean) checks this last numerical margin. It contradicts the upper bound in the only remaining two-orbit case. The final geometric step in the earlier proof identifies the unique residual orbit on the distinguished line. This improvement retains the global height hypotheses supplied in the question.
