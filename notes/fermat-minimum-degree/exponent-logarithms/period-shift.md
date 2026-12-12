# Permutation symmetry by translating harmonic sums

**Research draft.** Write $P=p-1=2g$ for a prime $p\ge11$ and let
$$
 I=\{a:3\le a\le p-2,\ a\text{ odd},\ p\mid\operatorname{num}B_{p-a}\}.
$$
Suppose there are integers $J\ge1$ and $B\ge0$ such that
$$
          2B+3J(J+1)\le g,\qquad
               a\le J\quad\text{or}\quad P-a\le B\qquad(a\in I).               \tag{109}
$$
Then for every rational effective divisor of degree through $p-1$ on $X^p+Y^p+Z^p=0$, the noncuspidal multiplicities in reduction at $p$ are invariant under all permutations of the three coordinates.

This criterion places the missing characters at the ends of the range. Their number may grow with $p$. The proof uses the arithmetic inputs of the [character test](irregular-index.md#the-three-tests-including-a-large-cusp). It requires neither a table of primes nor a height bound. It addresses only the symmetry step in the minimum degree problem and needs independent review.

## A relation on an interval

Suppose symmetry fails and put a failing full chart first as in [the derivation of (91)](irregular-table.md#a-rank-test-for-any-number-of-missing-characters). We may take $L$ to be the greatest of the three losses $\lfloor c/(p-c)\rfloor$ at cusps of size $c$. There is at least one noncuspidal point, so $c\le p-2$ and $L\le g-1$. Define
$$
 h_a(m)=[T^a]\prod_{i=1}^m(1-T/i)^{-1},\qquad
 e_a(m)=[T^a]\prod_{i=1}^m(1+T/i).
$$
Before eliminating the linear character in (91), read **all** the coefficients $z^{P-m}$ for $1\le m\le P-L$. The result is
$$
 \sum_{a\in I} x_a\big(h_a(m)-m^{-a}\big)
                  = y_1 e_1(m-1)+\sum_{a\in I} y_a e_a(m-1),                 \tag{110}
$$
with $x$ nonzero. Indeed $k=m-1$ in [(90)](irregular-index.md#comparing-the-three-charts), and partial fractions give
$$
              h_a(m)=\sum_{i=1}^m(-1)^{i-1}\binom mi i^{-a}.
$$
The high coefficient in (91) is $e_a(k)$ by reversing the product. The coefficient at $m=1$ gives $0=0$. None of these calculations requires a parity restriction on $k$.

Use the interval
$$
                     B+1\le m\le P-\max(B,L).
$$
Whenever $a=P-b$ with $b\le B$, we have $e_a(m-1)=0$ since $m\le a$, and $h_a(m)=0$ since the $m$th finite difference of $i^b$ vanishes and $b>0$. Consequently on this interval the function
$$
 F(X)=\sum_{a\in I,\ a\le J} x_a X^{-a}
                +\sum_{a\in I,\ P-a\le B} x_a X^{P-a}                         \tag{111}
$$
agrees at $m$ with a fixed linear combination of $h_j(m),e_j(m-1)$ for $1\le j\le J$. The powers in (111) are distinct, and $F$ lies outside the span of $1,X^{-1}$.

## A determinant over the rational function field

Work over $K=\mathbb F_p(X)$. Put $N=2J+1$ and for $r\ge0$ use the truncated series modulo $T^{J+1}$
$$
 H_r=\prod_{i=1}^r(1-T/(X+i))^{-1},\qquad
 E_r=\prod_{i=0}^{r-1}(1+T/(X+i)).
$$
Write subscripts $r,j$ for their coefficients. Form the rows
$$
        V_r=(1,H_{r,1},\ldots,H_{r,J},E_{r,1},\ldots,E_{r,J},F(X+r)).
$$
We claim that $V_0,\ldots,V_N$ have nonzero determinant. Here it suffices that $N<p$ and $J+B<p$.

First, if any row is in the span of its predecessors, every subsequent row stays in this span. Indeed $V_r\mapsto V_{r+1}$ is given by $X\mapsto X+1$ followed by a fixed linear map. Multiply the two series, sharing their constant coefficient, by $(1-T/(X+1))^{-1}$ and $1+T/X$ respectively, preserving the last entry. Thus it suffices to prove that there is no column relation valid for every $r\ge0$.

Put $D=1/(X^p-X)$. For an integer $l\ge0$,
$$
      H_{r+lp}=H_r(1+DT)^{-l},\quad E_{r+lp}=E_r(1-DT)^l,\quad
                      F(X+r+lp)=F(X+r).
$$
These follow from $\prod_{i\in\mathbb F_p}(X+i)=X^p-X$, with $T^p$ zero in the truncation. Consider the greatest positive series index $j$ with at least one nonzero coefficient $u,v$ on its pair in a proposed relation. The translated relation is a polynomial in $l$ of degree at most $j<p$ and vanishes throughout the prime field. Its coefficient of $l^j$ is $(-D)^j(u+v)/j!$, so $u+v=0$. For $j\ge2$, take the coefficient of $l^{j-1}$ and subtract the result for $r=0$ from that for $r=1$. Only
$$
 \frac{(-D)^{j-1}}{(j-1)!}\big(uH_{1,1}+vE_{1,1}\big)
    =\frac{(-D)^{j-1}}{(j-1)!}u\left(\frac1{X+1}-\frac1X\right)
$$
remains, an impossibility.

Any relation is therefore among $1$, $H_{r,1}-E_{r,1}=1/(X+r)-1/X$ and $F(X+r)$. The first two are independent. A relation involving the last would give $F(X+r)=a+b/(X+r)$ for $a,b\in K$ and all $r$. Then $Y^J(F(Y)-a-b/Y)$, of degree at most $J+B$, has the $p$ distinct roots $X+r$ in $K$. This contradicts (111), proving the claim.

## How many consecutive values are possible?

Multiply the determinant by
$$
            Q(X)=\prod_{q=0}^N(X+q)^{J+\min(q,J)+\min(N-q,J)}.
$$
The result is a polynomial. At $X=-q$ the last column costs at most $J$ powers. The $E$ columns have only simple poles in rows $r>q$ and hence cost at most $\min(N-q,J)$. If $q>0$, replace each $H$ column of index $j$ by itself minus the column of index $j-1$ divided by $X+q$, proceeding in descending order and using the shared constant column. In rows $r\ge q$ this removes the offending factor. Only simple poles in rows $r<q$ remain, costing at most $\min(q,J)$. For $q=0$ there is no $H$ pole to begin with. There are no other finite poles.

The degree of $Q$ is $5J(J+1)$. For the order at infinity take successive forward differences in $r$ at zero, a lower triangular operation with diagonal one. With falling and rising factorials denoted by underlines and overlines,
$$
 \Delta^k H_0=\frac{T^{\underline{k}}}{(X+1-T)^{\overline{k}}},
 \qquad
 \Delta^k E_0=\frac{T^{\underline{k}}}{X^{\overline{k}}}.
$$
For a starting row $r$, multiply the respective formula by $H_r$ or $E_r$ and replace $X$ on the right by $X+r$ inside the factorial. Taking the next difference proves these formulas by induction. Thus row $k$ in the series columns is $O(X^{-k})$. Subtract the corresponding $E$ column from each $H$ column to gain one more power in each of $J$ columns, since the leading terms coincide. The last column in row $k$ is $O(X^{B-k})$ by differencing Laurent series at infinity. Hence the polynomial has degree at most
$$
         5J(J+1)+B-N(N+1)/2-J=3J^2+J-1+B .
$$

For every start $m$ with $m,\ldots,m+N$ in the interval, this polynomial vanishes at $X=m$. Indeed multiplying $H_r(m)$ by the series of $h_j(m)$ and $E_r(m)$ by the series of $e_j(m-1)$ supplies exactly the coefficients at the translated arguments. Thus (110) expresses the last column as a linear combination of the others. All denominators are nonzero. There are
$$
                        P-\max(B,L)-B-N
$$
distinct starts, strictly more than the degree bound by (109). This contradiction proves the assertion. More generally the same calculation works for $P>2B+\max(B,L)+3J(J+1)$ when a sharper estimate for the cusp loss is available.

## Checks

Run `python period_shift.py` with python-flint and assertions enabled. The [calculation](period_shift.py) compares 19,980 pairs of harmonic coefficients with the binomial and high-coefficient formulas, tests the period translation over $\mathbb F_{23}(X)$ and computes twelve determinants over rational function fields at $p=23,41,79$. For $J=3,5,7,9$ and $B=5$ the test functions attain degrees $34,84,158,256$ after clearing the displayed denominator.

[PeriodShift.lean](PeriodShift.lean) checks the field identities for the translation factors, elimination of the highest coefficient pair given the leading equations, the one-step difference multipliers and the degree and interval arithmetic. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/PeriodShift.lean` from `notes/uniform-fermat/lean`. The arithmetic geometry, series identities and determinant argument are outside Lean.
