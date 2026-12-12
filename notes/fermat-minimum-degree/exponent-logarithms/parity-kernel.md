# A parity identity excludes arbitrary rational functions at the sixth roots

**Research draft.** Fix integers $C,H\ge1$. Write $g=(p-1)/2$. At all sufficiently large regular primes, through degree $g+C$, the following assertions hold.

* Two rational effective divisors on $X^p+Y^p+Z^p=0$ with the same reduction are equal if every **nonstandard node outside $\mathbb F_p$** occurs with multiplicity at most $H$.
* Under the same multiplicity bound the Galois orbit of any noncuspidal point contains all its coordinate permutations. Outside the standard pair the degree is divisible by six and the point field has an $S_3$ subgroup of automorphisms.

There is no bound on the multiplicities at cusps, at the pair $w^2-w+1=0$, or anywhere in the prime field. This removes the bounds three and six from [the explicit interval result](quarter-det.md) for fixed $C,H$, at the cost of a much worse threshold. The threshold here is computable in principle.

In particular, along any sequence of failures at fixed $C$ and increasing regular primes, there must be a **nonstandard** node outside the prime field with multiplicity tending to infinity, chosen to maximize this multiplicity. Its permutation invariant has degree $f$ with $42f<2C+4$. To prove the last statement use [(239)](quarter-det.md#from-a-failure-to-a-small-matrix) and the saving seven on each of the $6f$ nodes once the multiplicity reaches four. The [saddle reflection argument](saddle-reflection.md) addresses the case of heavy nonstandard clusters separately. All arithmetic inputs and the new arguments need review.

## An irrationality theorem

Use the graph $H(X)$, now denoting a series instead of the multiplicity bound, and the columns $V_j(t)$ of [the determinant calculation](quarter-det.md#the-determinant). Fix an arbitrary odd integer $B$ in that calculation. Over a number field the formal series
$$
                        \sum_{j\ge0} c_j V_j(t)                               \tag{243}
$$
is **never a nonzero rational function**. The coefficients $c_j$ need no bounds. The sum is defined coefficientwise since the initial power is $2j$. The earlier determinant valuation rules out denominators integral at two with constant term one. Here we allow poles at arbitrary locations, even after extending the coefficient field.

### Conjugating parity

For a nonnegative integer $m$ put
$$
 T_{m+i,m}=8^i\,6^{3i}
          \frac{(b-3m/2)_{\underline{3i}}}{(2b-3m)_{\underline{3i}}}
                    [X^i]H(X)^{b-3m/2-3i},\qquad b=B/4 .
$$
Take the entries above the diagonal to be zero. We inserted the odd columns so that this lower triangular matrix has diagonal one. Its even columns are the coefficient vectors of $8^{-2j}V_j(8X)$. For each $k\ge1$ there is a rational function $A_k(N)$ over $\mathbb Z_{(2)}$ with denominator reducing to the constant polynomial one, satisfying
$$
 \begin{aligned}
           \sum_{k=1}^{n-m} A_k(n) T_{n-k,m}
            &=\mathbf1_{n-m\ {\rm odd}} T_{n,m} \qquad (0\le m\le n),\\
                  A_k(N)\bmod 2 &=\mathbf1_{k\text{ a power of two}} .
 \end{aligned}                                                               \tag{244}
$$
In particular each $A_k$ is bounded by one at every $2$-adic integer and preserves congruences modulo every power of two.

To prove this fix an arbitrary precision $L\ge1$ in the **lag** $y=n-m$, with $0\le y\le L$. Use the ring $\mathcal A$ of [the ratio calculation](quarter-det.md#interpolating-ratios) with two polynomial variables $N,Y$ and denominators reducing to one. The same calculation gives
$$
        \frac{T_{n-k,n-y}}{T_{n,n-y}}=P_k(n,y),\qquad
        P_k(N,Y)=(Y)_{\underline k}G_k(Y)R_k(Y)\qquad (0\le k\le L).
$$
This also holds for $k>y$, with a zero entry. Here are the precise substitutions. In $\alpha(Y)$ and $G_k(Y)$ replace $n$ by $N$. Use $L$ in place of the **summation cutoffs** $n$ in the backward recurrence for $r_h$ and the finite sum for $T_d(Y)$ defining $R_d$. At evaluation $j=(n-y)/2$ may now be half integral. The product and coefficient calculation still applies because $B-6(n-y)$ is odd. The factors $8^i$ are already included in the matrix. Thus $P_k$ reduces to $(Y)_{\underline k}$, and the denominator $T_{n,n-y}$ is nonzero by (237).

Reduce the fractions in $Y$ modulo $W(Y)=\prod_{y=0}^L(Y-y)$ over the corresponding ring of fractions in $N$ alone. A denominator reducing to one is invertible in this quotient. Indeed on the free module with basis $1,Y,\ldots,Y^L$ its multiplication matrix reduces to the identity, so the determinant is invertible. The $P_k$ form a basis by the same argument since their reductions are monic of degrees $k$. Express in this basis the polynomial
$$
                       -\sum_{k=1}^L\frac{(-2)^k}{2 k!}(Y)_{\underline k}.
$$
Its value at every $0\le y\le L$ is the parity indicator by the binomial theorem. Its constant basis coefficient is zero by evaluating at zero. The remaining coefficients are $A_k(N)$ as required. Their reductions follow from $v_2(k!)=k-s_2(k)$, where $s_2(k)$ counts the ones in the binary expansion. This valuation identity follows by summing $\lfloor k/2^i\rfloor$ over $i\ge1$. Finally each coefficient is independent of $L\ge k$ by the triangular equations at $y=0,\ldots,k$ for all integers $n\ge L$. For two different cutoffs simply take $n$ beyond both.

Consequently, if $F(X)$ is (243) at $t=8X$ with coefficients $r_n$, set $r_n=0$ for negative integers. We have at all integers $n$
$$
                \mathbf1_{n\ {\rm odd}} r_n
                       =\sum_{k\ge1} A_k(n)r_{n-k} .                         \tag{245}
$$
Only even input columns are used. The next argument applies to any family with the continuity, bound and reductions in (244).

## Moving poles inside the unit circle

Suppose $F$ is nonzero rational. Split the denominator over a finite extension of $\mathbb Q_2$, using an embedding of the coefficient field. Write its partial fractions in powers of $(1-\alpha X)^{-1}$ with $\alpha\ne0$, plus a polynomial. For large positive $n$,
$$
                         r_n=\sum_\alpha P_\alpha(n)\alpha^n ,
$$
where the $P_\alpha$ are polynomials. We will change (245) to the coefficient sequence for the Laurent expansion with **all poles of absolute value less than one expanded in negative powers**. A direct reduction of the original Taylor series modulo two could lose the entire identity because its coefficients can be unbounded.

If $M=\max|\alpha|_2>1$, let $s_n$ be the sum over $|\alpha|_2=M$, now defined on **all integers**. It separately satisfies (245). To see this, fix $\alpha_0$ of this absolute value. Divide the equation at $m$ by $\alpha_0^m$. All the normalized entries $r_l/\alpha_0^l$ for $l\in\mathbb Z$ are bounded, and the $k$th summand now carries $\alpha_0^{-k}$. Thus the tail tends uniformly to zero. Take $m=n+j!$ and let $j$ tend to infinity. For each fixed lag $k$, $m-k$ tends to $n-k$ in the $2$-adic topology and to positive infinity in the ordinary order. The parity stabilizes. The coefficient $A_k(m)$ tends to $A_k(n)$, and $(\alpha/\alpha_0)^{j!}$ tends to one on the top group, since the unit group modulo each positive power of the maximal ideal is finite. All smaller groups tend to zero. We obtain (245) for $s$ at $n$ after multiplying back.

Subtract $s$ and iterate on the remaining groups of absolute value greater than one. The negative tail already subtracted tends to zero at negative infinity, so the boundedness after division by any next $\alpha_0^l$ remains true. At each step all sums converge. This gives a bounded two-sided sequence $u_n$ satisfying (245) with $u_n\to0$ as $n\to-\infty$.

It is precisely the indicated Laurent expansion. In fact $(1-\alpha X)^{-d}$ contributes $\binom{n+d-1}{d-1}\alpha^n$ at nonnegative $n$. Subtracting this polynomial-exponential on every integer leaves the negative expansion $(-\alpha X)^{-d}(1-1/(\alpha X))^{-d}$ by the negative binomial identity. Multiplying the sequence by the denominator polynomial therefore recovers the numerator coefficientwise. In particular it is nonzero.

Scale $u$ to maximum absolute value one, possible by discreteness. Its reduction is a nonzero formal Laurent series $U$ over the residue field, rational since we may clear the relation to the numerator with an integral denominator polynomial having nonzero reduction. Indeed scale the denominator so its largest coefficient has absolute value one. Its product with the scaled sequence is then an integral polynomial. Reduction of the infinite sum in (245) is valid because the tail tends to zero. It gives
$$
        X U'(X)=U(X) S(X),\qquad S(X)=\sum_{i\ge0} X^{2^i}.
$$
But $S^2+S=X$ in characteristic two. A rational solution $A/B$ would give $A^2+AB=XB^2$ with $B\ne0$. If $\deg A\le\deg B$ the left side has too small a degree. Otherwise it has even degree and the right side has odd degree. This contradiction proves the irrationality theorem.

## Returning to finite characteristic

Fix the odd integer $B$ and bounds $d_1,d_2\ge0$. The following condition is impossible for all sufficiently large primes, once the precision $l$ is sufficiently large:
$$
           D(t)\sum_{2j\le l} c_j V_j(t)=Q(t)\pmod{t^{l+1}},\quad
           \deg D\le d_1,\ \deg Q\le d_2,\quad D(0)=Q(0)=1 .                 \tag{246}
$$
Here both polynomials and the scalars are allowed to vary in the algebraic closure of the prime field. More precisely, there is a fixed $l_0$ at which the equations are inconsistent for all sufficiently large primes. Longer precisions need only the coefficients through $l_0$.

Indeed solve for $c_j$ from coefficient $2j$ successively. The diagonal is one. The remaining equations are polynomials over $\mathbb Q$ in the nonconstant coefficients of $D,Q$ alone. If the ideal of **all** equations were proper, a maximal ideal would give a simultaneous solution over a number field by the field form of the Nullstellensatz. This contradicts (243). Thus there is a finite expression for one in the ideal. Its coefficients and the finitely many graph and column coefficients used have only finitely many denominator primes. Outside these primes the expression still proves inconsistency. A search through increasing finite sets of equations and multiplier degrees computes such a certificate. This is an effectivity argument without a practical bound for the search.

## Allowing arbitrary small clusters

Use $H$ again for the fixed multiplicity bound. Consider one of the failed comparisons of [the interval argument](quarter-det.md#from-a-failure-to-a-small-matrix) at $d\le g+C$, taking $p$ large. Write $H_0$ for the multiplicity at each sixth root, $K$ for the cusp count before any padding, and $M$ for all remaining torus reductions with multiplicities. Put
$$
 L=\sum_{\substack{x\notin\mathbb F_p\\x\ \mathrm{nonstandard}}}
            \min(2s_x,7)+
    \sum_{\substack{x\in\mathbb F_p\\x\ \mathrm{nonstandard}}} s_x .
$$
The pole budget in (239) satisfies $U\le4H_0+2M-L$, whence $K+2L<4C+8$. Since $M\le HL$, both $K$ and $M$ are bounded in terms of $C,H$. The split case is impossible for large $p$ since the actual cost on the pair is then at most $2H_0$.

In the nonsplit case replace $H_0$ by the effective length $h$ in the first difference. The nonzero rational function of the third negative moment cannot have $h<4$ by the bounded remaining costs. Its direct pole count gives $p\le4h+2K+2M-10$. Consequently
$$
                        10-2K-2M\le 4h-p\le 2C-1 .
$$
Thus $B=4h-p-16$ ranges over a fixed finite set of odd integers, and $h$ tends to infinity.

Use [the two-end identity (165)](half-window.md#the-common-series-at-the-pair). The clearing polynomial can be taken as $D(Z^3)$ with $D(0)=1$ and bounded degree. Indeed for the three cube-root cusp parameters use $K+1$ factors per parameter. Every padded cusp size is at most $K$. For each nonstandard torus parameter take its full pole budget from (239), including any omitted argument. These factors occur in triples under $Z\mapsto\rho Z$, $\rho$ a primitive cube root of unity, by permutation symmetry in reduction. Their constant terms may all be normalized to one. Thus $3\deg D\le3(K+1)+2M$. The numerator in (165) has degree $3\deg D+4h-p-13$ with nonzero constant term. Taking only its multiples of three gives a polynomial in $t=Z^3$ of bounded degree.

For every fixed precision, once $p$ is sufficiently large the [coefficient extraction in (241)](quarter-det.md#from-a-failure-to-a-small-matrix) therefore gives (246), after dividing by the constant term of the numerator. The needed precision is independent of $p$ by taking the maximum of the finitely many $l_0$ above. Indeed the other terms are regular at the relevant end before the shift by $2(h-4)+1$, the falling factorials are units and $3l_0<h-4$ eventually. This is impossible by the finite-characteristic result. The same [return from divisors to points](orbit-lift.md#consequences-for-the-point-field) as before proves the stated conclusions.

## Checks

Run `python parity_kernel.py` with python-flint and assertions enabled. The [program](parity_kernel.py) obtains (244) by exact triangular matrix inversion and checks 22,176 residues and 75,075 congruences in the row variable, with eleven odd parameters. [ParityKernel.lean](ParityKernel.lean) proves the polynomial contradiction after clearing the Artin–Schreier equation, the finite column summation, normalization identities and the pole budget implications. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/ParityKernel.lean` from `notes/uniform-fermat/lean`. The interpolation, $2$-adic limit, Laurent reduction, ideal argument and arithmetic applications remain outside Lean.
