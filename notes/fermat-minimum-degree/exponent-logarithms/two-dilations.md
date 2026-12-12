# Permutation symmetry at every exponent of irregularity two

**Computer-assisted research draft.** Let $p\ge11$ be a prime, $P=p-1=2g$, and
$$
 I=\{j:3\le j\le p-2,\ j\text{ odd},\ p\mid\operatorname{num} B_{p-j}\}.
$$
If $|I|\le2$, every rational effective divisor of degree through $p-1$ on $X^p+Y^p+Z^p=0$ has permutation-invariant multiplicities on its noncuspidal reductions at $p$. There is **no restriction on the positions** of the two indices. This is a result about reduction. The exact minimum in characteristic zero is still open for general primes.

We use the [regular case](../cyclotomic-reduction/exponent-orbits.md), the [single-index case and character test](irregular-index.md), the [finite check below $2^{31}$](irregular-table.md) and the [two-index argument with smaller index through 511](two-indices.md). The new case is
$$
                        p>2^{31},\qquad I=\{a,b\},\quad 513\le a<b .
$$
The arithmetic inputs, new arguments and computer certificates need independent review.

## A support bound by dilation of the finite logarithm

This step works for any nonempty $I$. Suppose symmetry fails and take a failing full chart. Let $d$ count noncuspidal reductions with multiplicity and let $\mu$ be the signed difference of the multiplicity measure with its transposition in this chart. Write $z$ for the affine coordinate. As in [(89)](irregular-index.md#inverting-the-missing-moments),
$$
        U_\mu(z)=\ell(z)\sum_y\frac{\mu_y}{z-y}
                  =\sum_{j\in I} x_j(G_j(z)-G_1(z)),\qquad x\ne0 .
$$
Here $G_1=\ell(z)/(z(1-z))$ and $\ell(z)=\sum_{i=1}^{P}z^i/i$. Define $L_j(T)=\sum_{i=1}^P i^{-j}T^i$. Use $T=z/(z-1)$, so $z(1-z)\partial_z=T\partial_T$. Applying the recurrence for $K_j$ to $z=-T/(1-T)$ gives
$$
      z(1-z)G_j=K_{p-j}=-L_j(T)/(1-T^p).
$$
Indeed the positive power $p-1-j$ of $T\partial_T$ kills terms at multiples of $p$. Thus
$$
 \sum_{j\in I}x_j L_j(T)=R(T)L_1(T),\qquad
 R(T)=\sum_{j\in I}x_j+z(1-z)\sum_y\frac{\mu_y}{z-y}.                         \tag{196}
$$
The rational function $R$ is regular at zero, nonconstant by the nonzero simple fractions, and of degree at most $2d$. The last assertion uses $\sum_y\mu_y=0$ at infinity and at most $2d$ distinct poles before the coordinate change.

Let $r$ be the number of nonzero $x_j$. Choose any $M$ prime to $p$ with at least $r+1$ divisors. We claim
$$
                         p<(M+1)(2dM(r+1)+1).                                \tag{197}
$$
It suffices to argue under the reverse weak inequality, so $M<p$. Take $r+1$ distinct divisors $k$ of $M$. Over an algebraic closure sum (196) at $\xi T^{M/k}$ for $\xi^k=1$. Through degrees below $p$ the left side becomes
$$
                        \sum_j x_j k^{1-j} L_j(T^M).
$$
On the right use the formal logarithm identity
$$
               L_1(\xi T^{M/k})\equiv\sum_{\eta^{M/k}=\xi} L_1(\eta T)
                                      \pmod{T^p},
$$
which also follows by summing powers. Pick scalars $c_k$, not all zero, killing each of the $r$ columns $k^{1-j}$. We obtain
$$
       \sum_{\eta^M=1} S_\eta(T)L_1(\eta T)\equiv0\pmod{T^p},\qquad
       S_\eta(T)=\sum_k c_k R((\eta T)^{M/k}).                               \tag{198}
$$
Already $S_1\ne0$ because the first nonconstant Taylor term of $R$ gives a unique lowest positive degree from the largest $k$ with $c_k\ne0$. Clear denominators simultaneously. At each $k$ there are just $k$ different substitutions into $R$, each of degree $M/k$. Thus all polynomial coefficients have degree at most $D=2dM(r+1)$ and the common denominator is a unit at zero.

For clarity, no nonzero polynomial coefficients $P_\eta$ of degree at most $D$ can satisfy (198) in the assumed range. At each $D<n<p$ the coefficient reads
$$
             \sum_{\eta^M=1}\eta^n\sum_{i=0}^D
                          \frac{[T^i]P_\eta\,\eta^{-i}}{n-i}=0 .
$$
Fix a residue of $n$ modulo $M$. Multiplication by $\prod_{i=0}^D(n-i)$ gives a polynomial of degree at most $D$ in $n$ since the factors $\eta^n$ are fixed. The interval contains at least $D+1$ distinct arguments per residue by $p\ge(M+1)(D+1)$. Evaluating the resulting polynomial identity at each $i$ isolates one coefficient per $\eta$. The $M$ residues give the invertible Fourier matrix, forcing all coefficients zero. This proves (197).

For two indices use $M=4$. Even with just one nonzero coordinate we have $p<120d+5$. In every chart a cusp count $c$ satisfies $c+d\le p-1$, so $c<119(p-c)$. In particular the largest loss $L=\max\lfloor c/(p-c)\rfloor$ in the [character test](irregular-index.md#the-three-tests-including-a-large-cusp) is at most 120, a convenient rounded bound.

## Removing the linear character

Put $n=p-2$, and apply the [cyclic sum on the three charts](irregular-index.md#comparing-the-three-charts) to $U=U_\mu$. The result
$$
             V(z)=U(z)-z^n U(1/z)-(1-z)^n U(1/(1-z))
$$
is symmetric under $z\mapsto1-z$ and satisfies $z^nV(1/z)=-V(z)$. This follows directly from $U(1-z)=U(z)$ and oddness of $n$, or by alternating the measure. Each of the three charts has the known character restriction. Consequently
$$
                V=v_1G_1+v_a G_a+v_bG_b+P_0,\qquad \deg P_0<L.
$$
For $L=0$ the error is zero. For $1\le m\le513$ compare coefficients at $z^{m-1}$ of
$$
                    (1-z)^n V(1/(1-z))=z^n V(1/z).
$$
The formula following (89) gives the transformed coefficients $m^{-j}$ on the left. On the right $G_a,G_b$ have zero coefficient because $m\le a$, while the coefficient for $G_1$ is $H_{m-1}$ with $H_i=\sum_{j=1}^i1/j$. The error contributes only on the left, giving
$$
          v_a m^{-a}+v_b m^{-b}=v_1(H_{m-1}-1/m)-Q(m),\qquad
          Q(m)=\sum_{i<L}[z^i]P_0\binom{m+i}{i+1}.
$$
Indeed the transformed factor for $z^i$ is $(1-z)^{p-2-i}$. Thus $\deg Q\le120$.

Take $c_k$, $k=1,2,3$, not all zero, with $\sum c_k k^{-a}=\sum c_k k^{-b}=0$. Sum the equations at $km$ for $1\le m\le171$ with these weights, and take the difference at $m+1$ and $m$. On the 170 arguments this makes $v_1$ times the rational function
$$
          \sum_{k=1}^3 c_k\left(\frac2{km}+
          \sum_{i=1}^{k-1}\frac1{km+i}-\frac1{k(m+1)}\right)
$$
equal to a polynomial of degree at most 119. The common denominator $m(m+1)(2m+1)(3m+1)(3m+2)$ makes the two sides polynomials of degree at most 124. Hence the identity holds rationally. At $m=-1/k$ the largest $k$ with $c_k\ne0$ gives a unique pole, also when $k=1$. Thus **$v_1=0$**.

Write $F(i)=x_a i^{-a}+x_b i^{-b}$. Read the high coefficients of $V$ as in [(110)](period-shift.md#a-relation-on-an-interval). The cyclic sum on $G_1$ vanishes, and $v_1=0$ removes the harmonic term. For some scalar $u$ we obtain
$$
       \sum_{i=1}^m(-1)^{i-1}\binom mi F(i)-F(m)
            =u e_a(m-1),\qquad 1\le m\le\min(b,P-L),                         \tag{199}
$$
where $e_a(l)=[T^a]\prod_{i=1}^l(1+T/i)$. Here $e_b(m-1)=0$ on the chosen interval. Taking $m=2$ gives $F(1)=F(2)$.

## When the two values at 2 are distinct

First suppose $x_a x_b\ne0$ and $\alpha=2^{-a}\ne\beta=2^{-b}$. Then $F(1)\ne0$ since otherwise the two equations at 1 and 2 would kill both coefficients. Rescale so $F(1)=1$.

Use the product algebra $\mathbb F_p^2$ with identity $\mathbf1=(1,1)$. Put $f(i)=(i^{-a},i^{-b})$ and $\eta=f(2)-\mathbf1$. The functional with weights $x_a,x_b$ sends $\mathbf1,\eta$ to $1,0$. Write
$$
       \eta^2=z\mathbf1+t\eta,\qquad
       t=\alpha+\beta-2,\qquad z=-(\alpha-1)(\beta-1).
$$
Then $z\ne0$ since if either $\alpha$ or $\beta$ equals one both must, by the weights. In particular
$$
                             1+t-z=\alpha\beta\ne0 .                           \tag{200}
$$
Define $D_i,E_i$ by $f(i)=(1+zD_i)\mathbf1+E_i\eta$. Thus $F(i)=1+zD_i$. The constant sequence solves (199) through 168, where the right side is zero. Consequently $D$ satisfies the same homogeneous equation. Multiplying in the algebra gives
$$
 \begin{aligned}
 D_{ij}&=D_i+D_j+zD_iD_j+E_i E_j,\\
 E_{ij}&=E_i+E_j+z(D_iE_j+D_jE_i)+t E_iE_j .                                 \tag{201}
 \end{aligned}
$$
We have $D_1=D_2=E_1=0$, $E_2=1$, $D_4=1$ and $D_3=1/2$ by (199) at four. Write $w=E_3$. In particular
$$
 \begin{aligned}
 E_i&=D_{2i}-D_i,\\
 D_{4i}&=D_{2i}+1+zD_i+(1+t)E_i,\\
 D_{3i}&=1/2+(1+z/2)D_i+wE_i .
 \end{aligned}
$$

These equations determine $D$ through 168 over the polynomial ring in just $t,z,w$, with rational coefficients integral at the prime in question. Here is the elimination in increasing even steps $m\ge6$.

* For $m\equiv0,6,8\bmod12$, use $4\mid m$ or $3\mid m$ to compute $D_m$. Then (199) for $D$ determines $D_{m-1}$ with coefficient $m$.
* For $m\equiv10\bmod12$ compute $D_{m-1}$ using $3\mid m-1$. The coefficient of $D_m$ in (199) is $-2$.
* For $m\equiv2\bmod12$ take two steps together. Compute $D_{m+1},D_{m+2}$ by divisibility by three and four respectively. The two equations on $D_{m-1},D_m$ at $m,m+2$ have determinant
$$
                  -m\binom{m+2}2+2\binom{m+2}3=-m(m+1)(m+2)/6.
$$
  This uses only $D$ at earlier known indices on the right, including $E_i=D_{2i}-D_i$. The case $4\bmod12$ has been included in the double step.

Now impose (201) for $5\le i\le j$, $\gcd(ij,6)=1$. Use the first equation if $ij\le168$ and the second if $2ij\le168$. Give $t,z,w$ weights $1,2,1$. Take all monomial multiples of the differences of the two sides of each polynomial equation through weighted degree eight. The [exact certificate](two_dilations.py) clears denominators and forms a matrix with 97 rows and 91 monomial columns. Two integer linear combinations of rows equal positive integer multiples of $1+t-z$. The multipliers have bit lengths 3210 and 4268, and their gcd has only prime factors at most 512. This contradicts (200).

For reproducibility, the script checks all the recurrences as polynomial identities before forming the matrix. It chooses 82 rows and columns using pivots modulo 65537 in each of two row orderings. It solves for the target over the rationals on the selected columns, then clears denominators and verifies the integer products on **all** columns. Thus no rank or probabilistic assumption at other primes is made.

## Coincident values or a single active coefficient

In every remaining case $F(2i)=\gamma F(i)$ for one $\gamma$. Write $C=F(1)$. Then $\gamma C=C$. Put $N=\min(a-1,g)$. We have
$$
                          F(i)=C\quad(1\le i\le N).                             \tag{202}
$$
Indeed use (199) at successive even $m$ through the first even integer at least $N$, which is at most both $a-1$ and $P-L$. The equation is homogeneous. Doubling gives $F(m)=C$ from the earlier values, and the coefficient of $F(m-1)$ is $m$. Compare with the constant sequence.

If $N=g$, doubling $g$ gives $C=F(-1)=-C$ by oddness. This makes $F$ zero on the entire group by (202) and oddness, impossible by independence of the two distinct characters. Hence $N=a-1<g$.

### Two active coefficients with nonzero sum

Rescale to $C=1$ and put $n=\lfloor\sqrt{a-1}\rfloor\ge22$. At every $1\le i\le n$ the values $F(i)=F(i^2)=1$ force $i^{-a}=i^{-b}=1$. Indeed the difference $F(1)F(i^2)-F(i)^2$ equals $x_ax_b(i^{-a}-i^{-b})^2$. So the subgroup $H$ of simultaneous roots has order $h=\gcd(a,b,P)$ and contains all integers through $n$.

For a set $S$ of positive integers at most $m$ with $m^2<p$, the ordered coprime pairs in $S^2$ give distinct ratios modulo $p$ by cross multiplication. At least $|S|^2-47m^2/100$ such pairs exist. To see this bound, subtract at most $\lfloor m/q\rfloor^2$ pairs per prime $q$. The sum of $q^{-2}$ through 19 plus $1/40$ is less than $47/100$, and the tail is bounded by summing $1/(q^2-1)$ over all odd $q\ge21$, which telescopes to $1/40$.

Taking $S=[1,n]$ gives $h\ge53n^2/100>a/3$ since $a\le(n+1)^2$. As $h$ divides the odd number $a$, this forces $h=a$. Now $a$ divides $b>a$ and $P>b$, so $4a\le P$ by parity. Enlarge $S$ by all $n<i\le2n$ with $\gcd(i,30)>1$. Each added integer belongs to $H$, by dividing by one of $2,3,5$. We still have $(2n)^2<p$. Counting residues modulo 30 gives $|S|\ge26n/15-2$ since the number of integers through $j$ coprime to 30 differs from $4j/15$ by at most one. For $n\ge100$ this gives
$$
             h\ \ge\ (26n/15-2)^2-(47/100)(2n)^2\ >\ (n+1)^2\ \ge\ a .
$$
For $22\le n<100$ the script counts the coprime pairs directly and obtains the same strict bound $h>(n+1)^2$. This contradiction finishes the case.

### A single root condition

If $C=0$ or just one coefficient is nonzero, then $F(i)=C$ is equivalent to $i^j=1$ for some $j\in\{b-a,a,b\}$. In the first case use $x_a=-x_b$, and in the second use the active character. The roots include $1,\ldots,a-1$ by (202) and also all even integers from $a+1$ through $2a-2$ by doubling. Thus $b\ge j\ge3(a-1)/2>a+11$. In particular (199) holds through $a+11$.

All even indices through $a+11$ still have $F(i)=C$. At odd $a\le l\le a+10$ write $(l+1)!(F(l)-C)=u D_l$ with new integers
$$
 D_l=[T^{l-a}]\prod_{i=1}^l(1+iT)
       -\sum_{\substack{a\le k<l\\ k\ {\rm odd}}}
            \frac{l!}{(k+1)!}\binom{l+1}k D_k .
$$
This follows at $m=l+1$ by subtracting the constant solution of the homogeneous equation and multiplying by $l!$. At every composite such $l$, the factors in a proper factorization are less than $a$, so $F(l)=C$ by the root condition.

Among $a,a+2,a+4$ one is divisible by three. With $A_i=\prod_{k=0}^{i+1}(a+k)$ we have
$$
 D_a=1,\qquad D_{a+2}=-A_2/24,\qquad
 D_{a+4}=A_4(7a^2+43a+62)/5760,\qquad
 D_{a+10}=-A_{10}G(a)/367873228800
$$
for an integer polynomial $G$. The first two values are units. If $3\mid a+4$, then $3\mid a+10$ too. The resultant of $7a^2+43a+62$ and $G$ is $-5871574039768399872$, whose prime factors are $2,3,7,13,2797,5587277$. Hence $D_{a+4}$ and $D_{a+10}$ cannot both vanish modulo $p$. In all cases $u=0$.

The even-step induction now extends (202) through $\min(b,P-L)-1$. If the minimum is $P-L$ this includes $g$, already impossible. Otherwise $1,\ldots,b-1$ are roots, and doubling $(b+1)/2,(b+3)/2$ adds two more since $b\le p-4$ by $B_2=1/6$. This contradicts $j\le b$ and completes the proof.

## Checks

Run `python two_dilations.py` with python-flint and assertions enabled. In addition to the matrix proof, `counts` verifies the prime sum bound, the discrepancy on a period of length 30 and the small counts. The function `tail` computes the $D_l$ as rational polynomials in $a$ and checks the divisions and resultant above. For interpolation it uses the fact that $[T^i]\prod_{k=1}^l(1+kT)$ has degree at most $2i$ in $l$. Its first difference is $l$ times the preceding coefficient at $l-1$, so this follows by induction. The $2i+1$ evaluations used are therefore sufficient.

Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/TwoDilations.lean` from `notes/uniform-fermat/lean`. [TwoDilations.lean](TwoDilations.lean) verifies numerical bounds, field identities, the variance argument, the two-equation elimination and consequences of the certificate. The dilation lemma, integer computations, arithmetic inputs and full theorem remain outside Lean.
