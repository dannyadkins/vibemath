# The coefficient size needed to split a Fermat line section

For nonzero integers $a,b,c$ with $\gcd(a,b,c)=1$, put
$$
 F(X)=a(1+X)^n+bX^n+c,\qquad H=\max(|a|,|b|,|c|).
$$
Let $R$ be the primitive part left after removing all factors $X$, $1+X$ and $X^2+X+1$, with their full multiplicities. These are the two affine cusps and the possible points where $x$ and $1+x$ are both roots of unity. Degree loss is bounded independently of the coefficients and $n\ge3$. A cusp is simple whenever it occurs. At any other multiple root, $t=(1+x)/x$ satisfies $a t^{n-1}=-b$. These ratios are distinct in characteristic zero, and the derivative has a simple zero there. Thus the quadratic occurs at most twice. The total degree of $F$ is $n$ or $n-1$.

**Conditional theorem (proof draft).** Assume the supplied all-fields radical-slope-one inequality. There are absolute $\delta>0$ and $N$ such that $R$ is irreducible over $\mathbb Q$ for all $n\ge N$ and $H\le\exp(\delta n)$. Equivalently, along every sequence $n\to\infty$, $\log H=o(n)$, the residual polynomial is eventually irreducible. The numerical value of $\delta$ is not obtained here.

This gives eventual irreducibility of all three named polynomials $E_n,S_n,T_n$ of Cauchy, Mirimanoff and Nanninga, including composite indices. Their defining sign triples are $(1,-1,-1),(1,-1,1),(1,1,1)$. Some infinite subfamilies already have unconditional proofs, including $S_n,T_n$ at odd indices. The all-index conjectures still require handling the initial exceptions. The theorem also covers triples that depend on $n$. [Definitions (1.1)–(1.3) and known cases](https://arxiv.org/html/2510.00020v4) · [Nanninga](https://doi.org/10.1017/S1446788712000195)

There is also an unconditional upper bound for the least $H$ permitting a split. Let $x,x'$ be the roots of $X^2+X+2$, so $1+x=-x'$ and $|x|=|x'|=\sqrt2$. The integers $s_n=x^n+(x')^n$ satisfy $s_0=2$, $s_1=-1$ and $s_{n+2}=-s_{n+1}-2s_n$, so $s_n$ is odd for every $n\ge1$. Take $(a,b,c)=(1,(-1)^n,-(-1)^n s_n)$. Then $X^2+X+2$ divides $R$ and $H\le2^{1+n/2}$. Since $\deg R$ grows with $n$, this gives an actual split for every sufficiently large $n$. If $M(n)$ denotes the least coefficient height admitting a reducible residual polynomial, the two bounds read
$$
                \exp(\delta n)<M(n)\le 2^{1+n/2}.
$$
The lower bound uses the supplied hypothesis. Determining the optimal exponential rate remains open in this argument.

## Upper bound for the sum of factor discriminants

Work along a sequence with $\log H=o(n)$. Set $A=m(Y-X-1)>0$, the logarithmic Mahler measure, equal by Jensen to the unit-circle mean of $\log^+|1+X|$. Let $f_i$ run through the distinct primitive irreducible factors of $R$, with positive leading coefficient $l_i$, degree $d_i$, representative root $x_i$, and $\eta_i=h([1:x_i:1+x_i])$. Put $D=\max d_i$ and $\mathcal D=\sum_i\log|\operatorname{disc} f_i|$. The preceding degree and multiplicity bounds ensure that $R$ is nonconstant for large $n$.

At a finite place $\max(1,|x|,|1+x|)=\max(1,|x|)$. At an archimedean place the equation bounds $|1+x|^n$ by $2H\max(1,|x|)^n$. Hence $\eta_i\le h(x_i)+\log(2H)/n$. The sum of $d_i h(x_i)=m(f_i)$ is at most $m(F)$ by multiplicativity and nonnegative Mahler measure of nonzero integral polynomials. Jensen on the unit circle gives $m(F)\le nA+\log(3H)$. In particular $\sum d_i\eta_i\le nA+o(n)$.

The determinant bound on the line applies to a nonmonic $f_i$ as well. For $d=d_i$ use the evaluations of all $d(d+1)/2$ monomials of degree at most $d-1$ on $(x,1+x)$. Substitution $Y=X+1$ identifies the integral quotient lattice with the monomials $1,X,\ldots,X^{d-1}$ independently of the leading coefficient of $f_i$. The relation covolume costs at least $\exp(d(d-1)A/2)$ by the Gram–Schmidt and Jensen argument. The squared Vandermonde of the complex evaluations is $|\operatorname{disc} f_i|/l_i^{2d-2}$. The finite part of $d\eta_i$ equals $\log l_i$ by the polynomial Gauss norm. These two leading-coefficient terms cancel exactly. Hadamard therefore gives
$$
 \log|\operatorname{disc} f_i|\le 2d(d-1)\eta_i-d(d-1)A+d\log(d(d+1)/2).
$$
Bounding the positive term with $d\le D$, retaining $D^2$ in the sum of the squared degrees, and using $\sum d_i\le n$, we obtain
$$
  \mathcal D/(n^2 A)\le 1-(1-D/n)^2+o(1).                 \tag{1}
$$
[Line determinant and lattice proof](dominant-factor.md#an-upper-bound-that-detects-an-unbalanced-factorization) · [Finite sum inequality in Lean](DominantFactor.lean)

## Lower bound from moving critical values

Write $m=n-1$. The finite critical ratios are the solutions of $t^m=-b/a$ other than $t=1$. Their critical abscissas are $x_0=1/(t-1)$. At these points
$$
  (t-1)^m F(x_0)=c(t-1)^m-b.
$$
Put $w=(c/b)(t-1)^m$. Work in $K_t=\mathbb Q(t)$. Its degree is at most $m$ and $m h(t)=h(b/a)\le\log H$. Silverman's generator inequality $\Delta_K\le2(d-1)h(z)+\log d$ for $K=\mathbb Q(z)$ of degree $d$, with $\Delta_K=\log|\operatorname{Disc}K|/d$, gives $\Delta_{K_t}\le 2\log H+\log n$. This use of the field generated by one critical ratio controls the discriminant error even when the coefficients move. [Silverman's inequality, stated as Theorem 29](https://msp.org/ant/2014/8-3/ant-v8-n3-s.pdf) · [Critical identities in Lean](MovingCoefficients.lean)

Discard rational primes dividing $6nmabc$, and also those dividing $a+b$ when $a+b\ne0$. Their combined log weight is $O(\log(nH))$. Elsewhere $t$ is a unit, and $t-1$ is a unit too: if $a+b\ne0$ use $a t^m=-b$; if $a+b=0$ use separability of $T^m-1$ modulo the prime, with $t\ne1$. Thus $w$ is a unit at every retained prime. For $w\ne0,1$ let $J_t$ be the normalized sum of $\log N\mathfrak q$ over good places where $v_{\mathfrak q}(w-1)=1$; otherwise put $J_t=0$. Include $t=1$ with zero contribution when it occurs.

At fixed supplied radical slope $1+\epsilon$ the inequality has the form
$$
 h(w)\le (1+\epsilon)\operatorname{rad}(w)+B_\epsilon\Delta_{K_t}
            +C_\epsilon(1+\log[K_t:\mathbb Q])^{E_\epsilon}.
$$
Every error here, including the discarded radical weight, is $o_\epsilon(n)$ uniformly along the sequence. The multiplicity-weighted sum of all zeros of $w-1$ at finite places is at most $h(w)+\log2$. Twice the good radical minus this last upper bound is a lower bound for $J_t$. Also $h(w)\ge m h(t-1)-\log H$. These give
$$
 J_t\ge \left(2/(1+\epsilon)-1\right)m h(t-1)-o_\epsilon(n)
$$
at $0<\epsilon<1$. The bound extends to $w=1$ by the height inequality just given and to $t=1$ by $h(0)=0$.

Each counted valuation forces a pair of roots of the **same** $f_i$ to have squared difference of valuation at least one. Indeed at a good prime $q$ the splitting field of $aT^m+b$ is unramified locally because the monic version has separable unit discriminant. In that field the critical abscissas have distinct reductions. The constant term at $x_0$ has valuation one and $F'$ has a simple zero there, since $q\nmid nmab$ and $x\mapsto(1+x)/x$ is étale at $x_0$. The reduction has contact order exactly two since $q\ne2$. Preparation gives an Eisenstein quadratic in that disk, and its roots lie in a single local orbit. No removed factor can meet the disk: its roots are already unramified at $q\nmid6$. The leading coefficient of $F$ is a unit at $q$, as is the leading coefficient of every primitive factor. All other root differences have nonnegative valuation. Summing over the different disks is therefore legitimate even when several reduce at the same rational prime. For each Galois orbit of $t$, summing the normalized $J_t$ over the orbit counts its geometric disks once: a place of residue degree $f$ contributes $f\log q$ in this sum. Consequently $\mathcal D\ge\sum_t J_t$. [Local discriminant argument](dominant-factor.md) · [Finite local checks](moving_critical.py)

The sum of $h(t-1)$ over all $m$ roots is at least the sum of $\log^+|t-1|$ for their complex values, by Galois invariance and nonnegative finite contributions. They form an equally spaced rotated circle of radius $|b/a|^{1/m}=1+o(1)$. The function $z\mapsto\log\max(1,|z-1|)$ is 1-Lipschitz, so its discrete mean tends to the unit-circle mean $A$. Thus $\liminf\mathcal D/(n^2 A)\ge 2/(1+\epsilon)-1$. Take the sequence limit first and then let the supplied slopes tend to one. Comparing with (1) proves $D/n\to1$.

## Exclusion of a smaller factor

For a root $x$ of any residual factor put $y=1+x$. Both $x$ and $y$ are units away from a set of rational primes of log weight $O(\log(nH))$. To see this, remove $X$ and $X+1$ when present. The leading coefficient of the resulting polynomial is $a+b$ or $na$. Its nonzero values at $0,-1$ have absolute values among $|a+c|,|na|,|(-1)^n b+c|,|nb|$, using the derivative at a removed simple root. Dividing out the quadratic preserves those absolute values, since it equals one at both endpoints. Include the primes dividing $abc$. At all other primes the integral root test applied in the two translated coordinates proves the unit assertion.

Zagier's theorem applied to $-x,1+x$ gives $\max(h(x),h(y))\ge c_0>0$ because the three exceptional factors were removed. Choose $z=x$ or $y$ attaining this maximum. The two numbers $-b x^n/c$ and $-a y^n/c$ sum to one, and their radical is $O(\log(nH))$, uniformly in the point field. The one corresponding to $z$ has height at least $n h(z)-\log H$. A single fixed supplied slope, with discriminant coefficient $B>0$, and Silverman's inequality in $\mathbb Q(z)=\mathbb Q(x)$ give
$$
  n h(z)\le 2B(d-1)h(z)+O\big(\log(nH)+(1+\log n)^E\big),\qquad d=[\mathbb Q(x):\mathbb Q].
$$
After division by $n h(z)$ the error tends to zero. Every residual factor therefore has degree at least a fixed positive fraction of $n$ eventually. Since one factor has degree $n-o(n)$ and the total degree is at most $n$, it occurs once and exhausts $R$. [Zagier, Theorem 1](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.2307/2152970/fulltext.pdf)

If the stated $\delta,N$ did not exist, for each $j\ge1$ one could choose a failing index $n_j\ge j$ with $\log H_j/n_j\le1/j$. This contradicts the sequence result. Taking primitive parts permits rational coefficients after a common scaling. The proof uses only the radical-slope-one clause with its degree error. The height estimates and their assembly into a uniform theorem are manuscript arguments awaiting independent review.

## Reproduction

From this directory run `python moving_critical.py` with python-flint and SymPy. It checks every eligible prime through 251 on three sign families, two further coefficient families, and sections with planted rational or quadratic factors. Across 182 sections it checks the upper determinant bound for 247 individual factors by interval arithmetic on all complex roots. A 2,048-point circle sum plus its Lipschitz error bounds $A$ from above, giving a lower bound on the right side of the determinant inequality. At each of the 1,104 valuation-one places it identifies the individual rational factor receiving the pair and verifies the accumulated discriminant divisibility at that prime. In the pinned environment in ../thirteen/lean, run `lake env lean ../../mirimanoff/MovingCoefficients.lean` to check the critical-value and derivative identities, the quantifier step, and the explicit quadratic factor with its coefficient bound.
