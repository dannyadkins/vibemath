# Recovering permutation orbits from the logarithm of one polynomial

**Research draft.** The algebra below takes place in characteristic $p$. It converts [the derivative condition (37)](derivative.md#statement) into an explicit transform of ordinary logarithmic derivatives of the polynomial of the divisor. It also gives coordinates in which one can test rank using matrices of width at most $(p-5)/6$, without factoring any polynomial. The rank needed at general primes remains open. No new global descent assertion is used here.

## The moments

Let $p\ge11$ be prime and $P=p-1=2g$. Set $L_j(y)=\sum_{k=1}^P y^k/k^j$, so $\ell=L_1$. Write $y=1-x$ in the notation of [the primitive (31)](primitive.md#the-polynomial-primitive). Consider a formal sum of noncuspidal roots of $\ell$, with multiplicities $m_y$ invariant under inversion. The multiplicities may be scalars in the algebraic closure. Write
$$
 S(k)=\sum_y m_y\frac{y^k}{(1-y)^p},\qquad
 A_j=\sum_{k=1}^P S(k) k^{-j}.
$$
We have $S(p-k)=-S(k)$, $A_1=0$ and $A_j=0$ for even $j$. For integer multiplicities put $H(T)=\prod_y(1-yT)^{m_y}$. Then for odd $1\le j\le p-2$,
$$
              A_j=-(p-j)!\,[h^{p-j}]\log\frac{H(e^h)}{H(1)} .                 \tag{46}
$$
Indeed, for $T=e^h$ modulo $h^p$ we have $T^p=1$. Summing the finite geometric progression gives
$$
 \sum_{k=1}^P S(k)T^k
   =\sum_y m_y\left(\frac{1}{1-yT}-\frac1{(1-y)^p}\right)
   =-T H'(T)/H(T)+\text{constant}.
$$
Extract degree $P-j>0$ and use $k^{P-j}=k^{-j}$. For scalar multiplicities extend (46) by linearity on the logarithms.

## Eliminating the squared denominators

Write $\beta_i=b_i'(0)=-B_{p-i}/i$ for odd $i\ge3$, where $B_r$ is a Bernoulli number. Assume $\beta_3\ne0$ when using the normalized polynomials $R_n$. Denote by $H_j^{(1)}=\sum_{a=1}^j1/a$ the harmonic sums. For even $4\le n\le p-3$ and odd $1\le j\le p-2$, let $r$ be the least nonnegative residue of $j+1-n$ modulo $P$. Define
$$
 d_{nj}=
 \begin{cases}
 0&j<n-1,\\
 H_j^{(1)}&j=n-1,\\
 (\binom jr-1)/r&j>n-1,
 \end{cases}
 \qquad
 E_{nj}=B_r\big(1-(n-1)d_{nj}\big).
$$
The following two formulas use only inversion symmetry. Write $R_n$ for the sum of (34) over the formal divisor.
$$
 R_j(0)=\frac{\beta_j}{\beta_3}A_3-A_j\quad(j\ge3\text{ odd}),\qquad
 n\big(R_n'(0)-c_n'(0) A_3\big)=\sum_{j\ {\rm odd}}E_{nj}A_j.                \tag{47}
$$

To prove this, (31) at zero gives $F_j(1-y,0)=L_j(y)$ by induction, including the first equality by $\ell(1-y)=\ell(y)$. Put $Z_j(y)=\partial_U F_j(1-y,0)$. Then $Z_1=0$ and
$$
 Z_{j+1}'(y)=Z_j(y)/y-L_j(y)/(y(1-y)),\qquad Z_{j+1}(0)=0 .
$$
For the coefficient at $y^k$ the summand with index $a\le k$ is $-\sum_{t=1}^{n-1} k^{t-n}a^{-t}$. Separating $a=k$ gives
$$
 Z_n=-(n-1)L_n+\sum_{k=1}^P H_{k-1}^{(1)} k^{1-n}y^k
            -\sum_{1\le a<k\le P}\frac{a^{1-n}y^k}{k-a}.
$$
Now write
$$
 D(k)=\sum_y m_y\frac{y^k}{(1-y)^{2p}},\qquad
 I=\sum_{k=1}^P H_{k-1}^{(1)} k^{1-n}S(k),\qquad
 J=\sum_{1\le a<k\le P}\frac{a^{1-n}S(k)}{k-a}.
$$
The first identity in (47) follows from $c_j(0)=\beta_j/\beta_3$. For the second, direct differentiation of (34) gives $R_n'(0)-c_n'(0)A_3=J-I-\sum_{k=1}^P k^{-n}D(k)$, since $c_n(0)=0$.

The last sum is **exactly $J/n$**. On functions of $k=0,\ldots,P$ set
$$
 (\mathcal C f)(k)=\sum_{a=1}^P f((k+a)\bmod p)/a.
$$
This operator is skew-adjoint for the sum pairing and sends $k^l$ to $-l k^{l-1}$ for $1\le l\le P$ by the power sums. Since $\ell(y)=0$ and $D(k)-D(k+p)=S(k)$, unwrapping the terms with $k+a\ge p$ gives
$$
              (\mathcal C D)(k)=\sum_{t=0}^{k-1}\frac{S(t)}{t-k}.
$$
Pair with $k^{p-n}$ and use skew-adjointness. The $t=0$ term disappears by the power sums. The result is $n\sum k^{-n}D(k)=\sum_{1\le t<k\le P} k^{1-n}S(t)/(k-t)$. Changing $(t,k)$ to $(p-k,p-t)$ and using inversion turns this into $J$.


It remains to evaluate $(n-1)J-nI$. On the nonzero residues one has $S(k)=-\sum_{j\ {\rm odd}} A_j k^j$, by the power sums. Evaluate first with $S(k)=k^j$. In the expression for $I$ use
$$
 H_{k-1}^{(1)}=\frac{1}{P}\sum_{l=0}^{P-1}\binom Pl B_l k^{P-l}
$$
by Faulhaber's formula. The only contributing $l$ is $r$, even, giving $I=B_r$. For $J$ use the reversed expression from the preceding paragraph, valid also for this monomial. Then
$$
 I-J=\sum_{l=1}^j\sum_{k=1}^P k^{p-n+j-l}
                                      \sum_{t=1}^{k-1} t^{l-1}.
$$
For the inner sum use $\sum_{b=0}^{l-1}\binom lb B_b k^{l-b}/l$, subtracting one at $l=1$. The subtraction has zero total since $p-n+j-1$ is odd. The sole possible contributing $b$ is $r$. Thus $J-I=B_r\sum_{l=r+1}^j\binom lr/l=B_r d_{nj}$, including the empty sum when $r>j$. The lower limit matters. When $r>0$ and $j>r$, summing $\binom{l-1}{r-1}/r$ starts at $l=r+1$, giving the subtraction of one in $d_{nj}$. Restoring the coefficient $-A_j$ proves (47).

## The matrix in the moment coordinates

For every even $n$ in the range of (37), that equation is equivalent to
$$
 \sum_{j=3,5,\ldots,p-2}
     \big(E_{nj}+n\beta_{n-j}\,C(n-j-1,j-1)\mathbf1_{j<n-1}\big) A_j=0,       \tag{48}
$$
where the term with the indicator is omitted entirely outside its range. In fact $c_n'(0)=\sum_{i+j=n}\beta_i\beta_j/(2\beta_3)$ with both indices odd and at least three. Since $C(a,b)+C(b,a)=1$, the explicit multiples of $A_3$ in (47) cancel on substituting into (37). This gives (48), including the sign. Only the entries with $j<n-1$ use a regulator. For these entries $E_{nj}=B_{p+j-n}$.

## One variable for each geometric orbit

Assume now full permutation symmetry. Put
$$
 v=y(1-y),\quad Q=1-v,\quad t=Q^3/v^2,\quad d=\lfloor(g-1)/3\rfloor,\quad
 b=g-1-3d,\qquad
 T_p(t)=\sum_{i=0}^d\frac1{2i+1}\binom{g-i-1}{2i}t^{d-i}.
$$
Here $b=1$ for $p\equiv5\bmod6$ and $b=2$ otherwise. The monic invariant polynomial has nonzero constant coefficient. One has
$$
                        \ell(y)=v^{2d+1} Q^b T_p(t).
$$
Indeed $y,1-y,-1$ have power sum of order $p$ equal over the integers to $y^p+(1-y)^p-1$. Extract the coefficient at degree $p$ of $-\log(1-QX^2+v X^3)$ and negate it. The terms have indices $2a+3c=p$ with $c=2i+1$, $a=g-1-3i$. This gives the displayed polynomial after reduction.

Let $\Psi_t(T)=(1-T+T^2)^3-tT^2(1-T)^2$. The product of $1-y'T$ over the six substitutions of $y$ is $\Psi_t(T)$. Indeed $t$ is invariant under both generators and the polynomial is reciprocal with constant one. Check the roots for a generic $y$ and specialize the resulting rational identity. At a stabilizer of order $e$ each distinct point is counted $e$ times. At $t=0$ this is three times the standard pair. At $t=27/4$ it is twice the equal-coordinate orbit.

Use $z=e^h+e^{-h}-2$. By (46) the contribution of the six substitutions to $A_{p-2s}$ is
$$
 M_s(t)=-(2s)!\,[h^{2s}]\log\big((1+z)^3-tz\big)
                     \qquad(1\le s\le g).                                   \tag{49}
$$
Indeed $\Psi_t(e^h)=e^{3h}((1+z)^3-tz)$ and $\Psi_t(1)=1$. Since $z$ starts with $h^2$, this is a polynomial of degree **exactly $s$** with leading coefficient $(2s)!/s$. At $s=g$ it satisfies
$$
                           M_g(t)=2t^{g-d}T_p(t).
$$
To see this sum $\ell(y')/(1-y')^p$ directly. The three representatives $y,1-y,y/(y-1)$ each contribute twice by inversion. Using $\ell(1-y)=\ell(y)$ and $\ell(y/(y-1))=-\ell(y)/(1-y)^p$ gives $2\ell(y)Q^p/v^p$ and the asserted identity.

Let $t_1,\ldots,t_k$ be the distinct roots of $T_p$. Write $w_i$ for the multiplicity at one geometric point divided by its stabilizer order. Then
$$
            \sum_{i=1}^k w_i\big(M_s(t_i)-M_s(0)\big),\qquad 1\le s\le k,
$$
uniquely determine **every** $w_i$. Divide the polynomial in parentheses by $t$ and its leading coefficient. The resulting polynomials are monic of degrees zero through $k-1$. The evaluation determinant is Vandermonde, and all $t_i$ are nonzero. The centered moments can equivalently be formed from the total moments by subtracting $M_s(0)$ times the total noncuspidal degree divided by six. Thus they ignore the standard pair.

For the rank test substitute $M_{(p-j)/2}(t)$ for $A_j$ in (48). Where (37) applies the resulting polynomial vanishes at $t=0$ by the rational standard pair. Take its remainder modulo $T_p/\gcd(T_p,T_p')$. Evaluation over the splitting field is invertible on the residue space, so the coefficient rank is the geometric orbit rank. The line control is the functional summing the values at the roots of $T_p$ with their polynomial multiplicities. Indeed $T_p$ lifts to the invariant polynomial over the rationals by the same power-sum calculation, and the residual divisor on the line is a product of the $\Psi_t$. A repeated root in the finite field must count with its full multiplicity in this functional.

## Verification and limitations

Run `python moments.py` with python-flint and assertions enabled. For every prime from 11 through 167 the [program](moments.py) checks (47) directly in the quotient ring by $\ell(x)/(x(1-x))$, keeping repeated factors and pairing just the inversion in $y$. This gives 1,361 even-index comparisons. It also checks (49) as a rational identity by clearing denominators for all odd indices, and verifies both occurrences of $T_p$.

For $p=47,71,79,127,193,229$ the program evaluates (48) using the exterior constants of [the derivative calculation](derivative.py). The respective $(d,k)$ are $(7,7),(11,11),(12,11),(20,20),(31,30),(37,37)$. The centered moments have rank $k$ and the derivative equations have rank $k-1$ in each example, agreeing with the [larger calculation](geometric.py). At 71 the first $k-1$ equations still lose a rank. In particular the Vandermonde argument does **not** prove that the equations force the required centered moments in general.

[Moments.lean](Moments.lean) checks the orbit substitution, skew-adjointness, the paired cancellation and recovery given the degrees and normalized leading coefficients. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Moments.lean` from `notes/uniform-fermat/lean`. The characteristic-$p$ transform and the arithmetic hypotheses remain manuscript arguments.
