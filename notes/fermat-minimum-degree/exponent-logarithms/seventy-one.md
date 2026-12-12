# The degree-ten obstruction at exponent 71

**Computer-assisted proof draft.** The proposed result is $D(71)=66$. It uses [specialization and the three logarithm coordinates](README.md), the [fourth coordinate](fourth.md), and [permutation descent and the real unit computation](permutation-descent.md). The proofs and implementation still require independent review.

The residual orbits at 71 have sizes $6,12,24,24$. Through degree 65 the first calculation excludes every nonstandard lift of a divisor supported on the five standard centers. The four-coordinate permutation test forces every remaining closed point in that degree range to have permutation-invariant orbit. Its quotient divisor has degree at most ten. As in the split-prime tests, add copies of the sixth-root orbit to bring its degree up to ten. There are 808 patterns before padding and 271 distinct predicted signatures after padding.

## Power digits in characteristic five

Here $\operatorname{ord}_{71}(5)=5$. Write $L=\mathbb F_{3125}$, let $a^5=a+2$ generate $L^\times$ and use $\zeta=a^{44}$. The seven representatives of the Frobenius orbits of $\eta_i=\zeta^i+\zeta^{-i}$ are indexed by $1,2,3,6,7,9,18$. For $v\in L^\times$ write $\ell(v)=\log_\zeta(v^{44})\bmod71$. The absolute digit of a nonzero evaluation $H(\eta_i)$ is the difference of its digits at $5i$ and $i$, divided by four. This follows by taking the fifth power. The predicted differences are known even when index one has zero evaluation, by subtracting two predicted ratios. Thus the test can ignore a zero evaluation while retaining all the other digits.

A closed place of degree $j$ contributes the product of the $j$ conjugates of the cubic polynomial $H_e$ in [the permutation argument](permutation-descent.md#from-a-full-permutation-orbit-to-power-classes). Its digits add under union of divisors. A missing digit remains missing. A zero evaluation requires a triple with a zero coordinate since $x+\zeta^i y=0$ forces $z=0$. Such a triple is represented by $(1,-\zeta^h,0)$, hence has degree one or five. This also shows why the degree-ten test below needs only triples with nonzero coordinates.

## Places through degree nine

Use the [line and Newton-sum enumeration](binary.py) over characteristic five. For $5\nmid j$ the inverse exponent exists modulo $5^{6j}-1$, and in degree five use the full Newton equation. The inverse-exponent calculation uses the trace of inverse powers times the product to recover the sum of pair products, valid in all characteristics. The two centers are included separately.

| Degree | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Places outside the centers | 4 | 10 | 40 | 150 | 1,038 | 2,580 | 11,160 | 48,750 | 217,000 |

Seven degree-five places each lose one digit. Using all other places of degrees one through five with unrestricted repetitions gives sets of full digit vectors $G_i$ of sizes $1,6,31,156,781,4208,18763$ in degrees zero through six. Any partition of ten into parts at most five splits into groups of sizes $4+6$ or $5+5$. Indeed use a part of size four or five if present. Otherwise add parts until reaching at least four and at most six. Thus it suffices to test sums $G_4+G_6,G_5+G_5$, one incomplete place with $G_5$, and all pairs of incomplete places allowing repetition. For a part of degree $6\le j\le9$ test against the target set minus $G_{10-j}$. [The driver](five.py) uses exact finite-field operations. No combination passes.

## Covering degree ten

Write $Q=5^{10}$ and $K=\mathbb F_Q=L[\sqrt2]$. In an unordered projective triple fixed by $Q$-Frobenius the ordered coordinates are permuted up to a scalar. Multiplying the triple by a suitable common scalar over the algebraic closure removes this scalar since a $(Q-1)$st root exists. Three cases suffice. Repetitions in the search are harmless.

### Split triples

Normalize one coordinate to $-1$. List all $137544$ nonzero 71st powers $v$ in $K$ with a chosen root of each. If $1-v$ is in the list, run through all $71^2$ ordered pairs of roots, testing the triple with third coordinate $-1$. One may keep just the least $v$ under fifth powers and $v\mapsto1-v$, since the test uses the product of all ten conjugate polynomials. Before that reduction there are 8,887,283 ordered pairs.

### Two conjugate coordinates

Write the triple as $(x,x^Q,-1)$, with $x\in\mathbb F_{Q^2}$. Let $V=x^{71}$, so $\operatorname{Tr}(V)=1$ and $v=\operatorname{N}(V)$ is a 71st power in $K$. If $V\in K$, then $x^Q/x\in\mu_{71}\subset K$ has norm one, so it equals one and the split test covers the triple. Otherwise $Z^2-Z+v$ is irreducible, detected by its nonsquare discriminant. Taking a norm to $L$ preserves the square test by the finite-field Euler criterion.

For a chosen $r^{71}=v$ set $x_0=V^{4814041}r^{-35}$. Then $x_0^{71}=V$ by $71\cdot4814041-35(Q+1)=1$. Its norm is $r$ since $71\cdot4814041-70\equiv1\bmod Q-1$. Powering in the quadratic algebra gives the trace. Multiplication by $\zeta^j$ scales trace and norm by $\zeta^j,\zeta^{2j}$ respectively. With trace $t$ and norm $n$ the elementary coordinates of the triple are $(t-1,n-t,-n)$. Both orders of the conjugates give the same test. Before identifying conjugates and fifth powers there are 9,762,784 ordered nonsplit pairs.

### Three conjugate coordinates

The triple is $(x,x^Q,x^{Q^2})$. Its 71st powers come from a point of the projectivized trace-zero plane in $\mathbb F_{Q^3}$. On $\mathbb F_{Q^3}^\times/K^\times$ the inverse to 71st powering is
$$
 m=63130559804138,\qquad 71m=1+47(Q^2+Q+1).
$$
Take $\theta^3=d$ with $d$ a generator of $K^\times$. Since $Q\equiv1\bmod3$, the three conjugates of $\theta$ are $\theta,\omega\theta,\omega^2\theta$ for $\omega=d^{(Q-1)/3}$. Thus the projective trace-zero plane has representatives $\theta+t\theta^2$ and $\theta^2$. The cases $t=0,\infty$ give the standard sixth-root orbit, of degree one. For every nonzero $t$ take $x=(\theta+t\theta^2)^m$. One can identify $t$ with $\omega t$ by permuting coordinates and with $1/(d^2t^5)$ by taking the fifth power. The program marks every such image and checks that all $Q-1$ nonzero parameters are covered. For $x=A+B\theta+C\theta^2$ the elementary coordinates are
$$
 3A,\qquad 3(A^2-dBC),\qquad A^3+dB^3+d^2C^3-3dABC .
$$
[Lean](Fourth.lean) checks the symmetric identities and both exponent computations.

### Evaluation and controls

For the cubic polynomial $h(e)$ from a single triple, the digit of its tenfold conjugate product at $\eta_i$ is
$$
 \sum_{k=0}^4 5^{-k}\ell\!\left(\operatorname{N}_{K/L}
                    h(\eta_i^{5^k})\right)\pmod {71}.
$$
Indeed first take the coefficient norm product to $L$ by multiplying by the $5^5$-conjugate polynomial. Evaluate the remaining five coefficient conjugates using the inverse conjugations on the argument. Common projective scalars in $K$ have full norm in $\mathbb F_5^\times$, which has zero digit.

The [C++ search](ten.cpp) uses 977,457 evaluations for the first two types and 325,629 for the third. It misses none of the 926 distinct control signatures obtained by doubling each complete degree-five place signature from the separate Newton calculation. It hits none of the 271 targets. Together with the lower-degree tests, this excludes the remaining quotient divisors. The degree-66 polynomial from the distinguished line supplies the matching upper bound.

## Reproduction

Run `python certificate.py`, `python permutations.py` and `python five.py` here with python-flint, assertions enabled and a C++17 compiler. The last command calls both enumerations. From the pinned project in `notes/uniform-fermat/lean` run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Fourth.lean`. The Lean file covers algebraic steps of the fourth-coordinate and degree-ten arguments. The geometry, analytic estimates and enumeration are not fully formalized.
