# A rank test after simultaneous dilation of unit indices

**Research draft.** Keep [(264)](sparse-units.md#statement-over-the-residue-field) over $k=\overline{\mathbb F}_p$ at any prime $p\ge11$. This test allows a growing list of indices even at irregular primes. It uses only symmetry and the moment equations. The test does not apply to unrestricted lists, so the general arithmetic rank remains open. The argument needs independent review.

For any $1\le n\le g=(p-1)/2$, take the indices $a$ in the expression for $Y$ and include $1$. Replace each by the integer $b\in[1,g]$ congruent to $na$ up to sign modulo $p$. Let $I$ be the resulting set. Put
$$
              H(t)=\frac{\operatorname{lcm}_{b\in I}(t^b-1)}{t-1},
   \qquad e=\deg H=\sum_{\substack{j>1\\ j\mid b\ {\rm for\ some}\ b\in I}}
                          \varphi(j).
$$
If
$$
                  n(n+1)\big((n+1)e+n+n^2/2\big)<p,                        \tag{273}
$$
then the measure and unit vector are a common linear combination of the line and pair controls. The same conclusion holds if the test applies after first subtracting any combination of these controls.

In particular all indices up to $R$ can be used at once if
$$
                     4\sum_{j=2}^R\varphi(j)+3<p .
$$
Take $n=1$. Since $\varphi(j)\le j-1$ for $j>1$, this includes $R=\lfloor\sqrt{p/2}\rfloor$. For any fixed $n$, a list can include every index whose multiple by $n$ reduces up to sign to an integer at most $c_n\sqrt p$, for a sufficiently small positive constant $c_n$. This covers several intervals including indices proportional to $p$. For example at $p=10009$ with $n=2$, one may use all indices $1$ through $20$ and $4985$ through $5004$ together. Here $e=489$ from the totient sum through 40, and the left side of (273) is 8826.

## Two expansions on a Fermat cover

Subtract the sum of the coefficients times the line with its unit vector, keeping the names $\mu,Y$. Our coefficients $c_a$ now sum to zero. Use $D,\lambda$ as in [(266)](sparse-units.md#the-local-condition-and-a-small-support-test) and put $m=\lambda/2$. Write $P_a(x)$ for $P(x^a)$ reduced modulo $x^p-1$ to degree below $p$, with $P=\ell J_1$ and $J_b(t)=b(t^b+1)/(2(t^b-1))$. As in [(272)](sparse-units.md#a-finite-version-using-harmonic-sums),
$$
        W(x)=\ell(x)D(x)=m\ell(x)-\sum c_a P_a(x),\qquad
                    (1-x)W(x)+xW(1-x)=0 .                                  \tag{274}
$$
Here $P_{-a}=P_a$ because $[x^j]P=1/(2j)-H_j$ has matching values at $j,p-j$.

Work on the auxiliary curve $t^n+w^n=1$ at $(0,1)$, with parameter $t$, and use $x=t^n$. The polynomial $H$ clears the poles of
$$
                       A(t)=m-\frac1n\sum c_a J_b(t),
$$
where each $b$ matches its $a$. In fact the simple pole at one cancels by the zero sum. We have
$$
                    W(1-t^n)\equiv\ell(t^n)A(w)\pmod{t^{p-1}} .             \tag{275}
$$
Indeed near one, $J_b(w)$ and $n J_a(w^n)$ agree through degree $p-3$ in $w-1$, including the principal part, by the Bernoulli expansion and $b\equiv\pm na$. Now use (266), $\ell(1-x)=\ell(x)$ and the zero of $\ell(t^n)$ of order $n$.

For the expansion at zero note the exact filtering formulas modulo $t^p$,
$$
       \ell(t^n)\equiv\sum_{\xi^n=1}\ell(\xi t),\qquad
              P_a(t^n)\equiv\frac1n\sum_{\xi^n=1}P_b(\xi t).
$$
At degree $nj<p$ the second identity compares the coefficients of $P$ at $[j/a]$ and $[nj/b]$, which agree by reflection. Moreover
$$
           -\sum c_a P_b(t)=n\ell(t)(A(t)-m)+(1-t)^{p-1}R(t)
$$
where $HR$ is polynomial of degree at most $e$. Indeed the two terms without $R$ agree at one to order at least $p-1$ by the argument for (272). Clear $H$ and compare degrees. Hence
$$
             W(t^n)\equiv \sum_{\xi^n=1}
                  \left(A(\xi t)\ell(\xi t)+\frac{R(\xi t)}{n(1-\xi t)}\right)
                                 \pmod{t^p}.                                \tag{276}
$$

Substitute in (274), noting the factor $t^n$ on (275). Multiply by $H(w)\prod_{\xi^n=1} H(\xi t)$. This gives
$$
                  F_0(t,w)+\sum_{\xi^n=1} F_\xi(t,w)\ell(\xi t)
                                  \equiv0\pmod{t^p},                          \tag{277}
$$
with polynomials of total degree at most $d=(n+1)e+n$. The factor $1-t^n$ already clears $1-\xi t$. The log coefficients before clearing are
$$
                     (1-t^n)A(\xi t)+t^n A(w).                               \tag{278}
$$

## Independence to order $p$

Under (273), every $F_\xi$ in (277) must vanish in the function field. Suppose their span over $k$ in that field has basis $f_1,\ldots,f_q$, chosen from the list, with $1\le q\le n$. Write $F_\xi=\sum_i c_{i\xi} f_i$, so the scalar matrix has rank $q$. Put
$$
   L_i=\sum_\xi c_{i\xi}\ell(\xi t),\qquad
   \delta=t(1-t^n)\partial_t,\quad \delta w=-t^n w,\qquad
             h_i=\sum_\xi c_{i\xi}\frac{\xi t(1-t^n)}{1-\xi t}.
$$
Here $h_i$ is polynomial of degree at most $n$. At our branch $\delta L_i\equiv h_i\bmod t^p$ by the finite geometric series. Each application of $\delta$ preserves the ideal $(t^p)$ and increases polynomial degree by at most $n$.

Set $B_0=F_0$ and $B_{j+1}=\delta B_j+\sum_i h_i\delta^j f_i$. For $0\le j\le q$, (277) thus gives
$$
                      B_j+\sum_i L_i\delta^j f_i\equiv0\bmod t^p.
$$
The matrix of the $q$ columns of derivatives and the last column $B_j$ has determinant vanishing to order at least $p$. The total degree of the determinant is at most
$$
             \sum_{j=0}^q (d+jn)=(q+1)(d+qn/2).
$$
A nonzero polynomial function of degree $b'$ on this curve has order at most $n b'$ at the branch. Indeed the product over $w\mapsto\zeta w$, $\zeta^n=1$, reduces to a nonzero polynomial in $t$ of degree at most $n b'$ and includes the chosen branch. The curve is integral by Eisenstein at $t=1$ on $w^n-(1-t^n)$. Thus (273) forces the determinant to vanish identically.

The first $q$ rows of the derivative columns are invertible. By constant basis changes make the initial orders of the $f_i$ distinct. All are at most $nd<p$, so the leading determinant is Vandermonde since $\delta$ has leading part $t\partial_t$ at zero. We can therefore solve in the function field
$$
                            B_j+\sum_i y_i\delta^j f_i=0
                                    \qquad(0\le j\le q)
$$
using the same $y_i$ for every row. Differentiate the first $q$ equations and subtract the next $q$. Invertibility gives $\delta y_i=h_i$. Consequently
$$
                         dy_i=\sum_\xi c_{i\xi}\frac{\xi\,dt}{1-\xi t}.
$$
At the place $(t,w)=(\xi^{-1},0)$ this has residue $-n c_{i\xi}$ since $1-\xi t$ has order $n$. Exact differentials have zero residue, contradicting the rank. This proves independence.

## Recovering the two controls

It follows from (278) that $A(\xi t)=A(t)$ for each $\xi^n=1$. Thus $A(t)=a(t^n)$ for a rational function $a$ regular at $0,1,\infty$. The remaining equation reads
$$
                           (1-x)a(x)+x a(1-x)=0.
$$
In particular $a(0)=0$. We also have $a(x)+a(1/x)=2m$ by the cotangent formulas. Its poles, if any, are simple and number at most $e$. They form a union of complete sets of primitive roots of unity. Indeed upstairs the residue of $J_b$ at any $b$th root of unity $\alpha$ is $\alpha$, and taking $n$th powers preserves completeness as in [the small support test](sparse-units.md#the-local-condition-and-a-small-support-test). The pole set is stable under $x\mapsto1-x$. Since $3e<p$ by (273), the same integer sum of totients minus twice the Möbius values forces all poles to be primitive sixth roots.

The residues of $a(x)\,dx/x$ there agree by the displayed symmetry. If their common value is $u$, zero for the empty set, then
$$
                   a(x)=u\,x\frac{(x^2-x+1)'}{x^2-x+1}.
$$
The two sides have the same principal parts and are regular at infinity and zero at zero. In particular $m=u$. Near $t=1$, $D(t^n)-A(t)$ has order at least $p-2$ by (266) and the comparison for (275). Thus $D(x)-a(x)$ has this order at $x=1$. Its only poles are simple poles on the noncuspidal roots of $\ell$, at most $p-3$ of them, so it vanishes. This proves $\mu=uG$ after line subtraction.

Finally $x^2-x+1=(x^6-1)(x-1)/((x^2-1)(x^3-1))$ gives
$$
              -\sum c_a J_b(t)
                    =u(J_{6n}(t)+J_n(t)-J_{2n}(t)-J_{3n}(t)).
$$
All the indices here are less than $p$ by (273) and $p\ge11$. A finite list of $J_j$ with distinct indices below $p$ is linearly independent by taking the pole at a primitive root of the greatest index successively. Thus the corresponding equality of weighted powers holds for every even exponent $s$. Dividing by $n^s$ gives exactly $Y=uY(G)$ after the subtraction. This last argument never needs division by a Bernoulli number.

## Checks

Run `python unit_dilation.py` with python-flint and assertions enabled. The [program](unit_dilation.py) verifies 1,917 filtered column pairs at primes through 199, including the second branch computed by an explicit root series. At 10009 it checks the stated index list, totient count and inequality. Independently it uses polynomial substitution in [(272)](sparse-units.md#a-finite-version-using-harmonic-sums) for the 39 nontrivial columns, obtaining rank 38 already in the first 160 coefficients. The one relation is accounted for by the pair.

[UnitDilation.lean](UnitDilation.lean) proves the derivative system implication for arbitrary size, the residue and invariance steps, the pair factorization and scaling, and the determinant and interval inequalities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/UnitDilation.lean` from `notes/uniform-fermat/lean`. The function-field argument and the computations are outside Lean.
