# An inconsistency test for the irregular cup products

**Research draft requiring review.** The same [divided equations](period-regulator.md) which determine the regulator at a nonexceptional index can prove **nonvanishing** of symbols at an irregular index. This is useful because a one-dimensional space of possible cup products by itself allows the zero pairing.

We refer to [the McCallum–Sharifi conjecture and the result for $p<1000$](https://www.math.ucla.edu/~sharifi/publ/conjecture.pdf#page=3), [Sharifi's tables](https://www.math.ucla.edu/~sharifi/cup.html) and [the criteria of Fukaya and Kato, §7.2](https://www.math.ucla.edu/~sharifi/sharificonj.pdf#page=88) for context. Our aim is a direct test using the same matrix as for Fermat points. No priority claim for the numerical range is intended.

## Detecting torsion

Let $p\ge11$, $P=p-1$, $K=\mathbb Q(\zeta_p)$, $K^+$ its real subfield, and $R=\mathcal O_{K^+}[1/p]$. Use $\mathbb Z_p$ coefficients for the integral character projections. For even $8\le n\le p-3$ write $d=n-2$, $m=P-d$. Consider the equations (124), even when $p\mid B_n$. We may use just a subset.

**Test.** If the equations are inconsistent over $\mathbb F_p$, a combination of symbols of real cyclotomic $p$-units in character $m$ has order $p$ in $K_2(R)\otimes\mathbb Z_p$. In particular this detects a nonzero cup product if the $p$-primary group in that character has order $p$. The test does not assume Vandiver.

To prove this, use formal generators $e_i$ for even $0\le i<P$ and map them to the actual projections of $D(\zeta_p)=2-\zeta_p-\zeta_p^{-1}$. Thus $D(\zeta_p^a)$ has coefficients $\omega(a)^i$ for $a\ne0\bmod p$, where $\omega$ is the Teichmüller lift. No independence of these images will be needed.

For each weighted row $\rho$ take the actual symbol sum $A_\rho$ over $K$, and its boundary $V_\rho$ **written in the formal exterior square**, using the weights $-h^z$ lifted integrally and the exact projector in character $m$. Here use the original row scaling in (120) or the corresponding one for $\mathcal H_1$. The boundary is an equality after mapping the formal generators to $K^\times\otimes\mathbb Z_p$. By the weight calculation its reduction is supported entirely on the long pairs $r+s=P+m$, with entries the left matrix of (124).

Apply the functional on individual presentations
$$
             b_\rho=\frac{[m]\mathcal D(A_\rho)-\widehat W(V_\rho)}p\bmod p,
$$
where $\widehat W$ is applied after the map to units. This is integral before reduction by [(52)](pairs.md) and the comparison with the real exterior form in [(57)](full.md). There is **no** assertion of independence from the symbol presentation. All the differential and power series calculations leading to (124) concern the particular presentations there and require no hypothesis on $B_n$. Thus the right side in (124) is $b_\rho$ up to addition of a fixed linear combination of columns, from the last convolution term of (103).

By inconsistency there are lifted row multipliers $a_\rho$ such that, with $A=\sum a_\rho A_\rho$,
$$
                 \sum a_\rho V_\rho=pV,\qquad \sum a_\rho b_\rho\ne0\bmod p.
$$
The division giving $V$ is in the formal exterior square in character $m$, so $V$ still maps to a sum of cyclotomic wedges. Suppose its symbol vanished in $K_2(K)\otimes\mathbb Z_p$. Write $V=\partial T$ after mapping to the field, using the Steinberg presentation and flatness. Then $A-pT$ has boundary zero. Project $T$ to character $m$ first. On the even part of the global Bloch group the dilogarithm vanishes. Indeed by [Suslin's comparison and the rank theorem, Weibel VI §§5.2–5.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.VI.pdf#page=24), the even part is torsion. The invariants on $K_3$ up to torsion come by transfer from $K^+$, which is totally real and has $K_3$ of rank zero. Taking even parts of the surjection to the Bloch group is exact after inverting two. The $p$-adic dilogarithm kills torsion.

It follows that $\sum a_\rho b_\rho=[m]\mathcal D(T)-\widehat W(V)=0\bmod p$ by (52), a contradiction. The symbol of $V$ is killed by $p$ in the field because $pV=\partial A$. It lies in $K_2(R)$ since the entries are units. On the $p$-primary part this group injects into $K_2(K)$ by localization and the degree-two transfer. This proves the torsion assertion. When the group in this character has order $p$, reduction modulo $p$ is nonzero there, and remains nonzero over $\mathcal O_K[1/p]$ by transfer. The identification with the cup product is the one for the ring of $p$-integers in [McCallum–Sharifi, Proposition 3.1](https://arxiv.org/pdf/math/0202161#page=10).

## A simultaneous order check

Let $I_p$ denote all the even indices $2\le n<P$ with $p\mid B_n$. The first three even indices cannot occur. Suppose that for **every** $n\in I_p$ the inconsistency test succeeds and
$$
           \sum_{a=1}^{p-1} a^2\omega(a)^{n-2}\ne0\bmod p^3 .               \tag{128}
$$
Then all the detected classes survive modulo $p$ and together generate the entire $p$-primary part of $K_2(R)$.

In fact the [odd part of Birch–Tate](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.VI.pdf#page=49) gives its order at $p$ from $w_2(K^+)\zeta_{K^+}(-1)$. Inverting $p$ does not change this order since the residue group has order $p-1$. The factor $w_2$ has valuation one, by the action on the square twist of the $p$-power roots of unity. The zeta function factors as the Riemann zeta function and the Dirichlet factors of the nontrivial even powers of $\omega$. At $-1$ the latter values are
$$
    -\frac12 B_{2,\omega^{n-2}}
        =-\frac{1}{2p}\sum_{a=1}^{p-1}a^2\omega(a)^{n-2},
                            \qquad n=4,6,\ldots,P .
$$
Here the constant and linear sums in the Bernoulli polynomial vanish by nontriviality and evenness. The term $n=P$ has valuation $-1$, canceling $w_2$, and $\zeta(-1)$ is a unit.

For $n<P$ one has $B_{2,\omega^{n-2}}\equiv2B_n/n\bmod p$. Indeed write $a=\omega(a)(1+pu_a)$ modulo $p^2$. The sums of $a^n$ and $a^2\omega(a)^{n-2}$ are in ratio $n$ to $2$ modulo $p^2$ in the sense of cross multiplication, since $\sum\omega(a)^n=0$. The first sum is $pB_n\bmod p^2$ by Faulhaber's formula. Thus (128) gives order exactly $p^{|I_p|}$. There is a different character for each of the detected elements of order $p$, proving the claim. The argument also treats $I_p$ empty.

## The long pairs detect any nonzero pairing

Here is a separate uniform fact. A scalar-valued projection in character $m$ of the mod-$p$ symbol on the indicated real cyclotomic $p$-units is determined by its long pairs alone. It is enough to prove vanishing when those pairs vanish. In that case the value on $D(\zeta_p^x)\wedge D(\zeta_p^y)$ at nonzero $x,y$ is an alternating even homogeneous polynomial $T(x,y)$ of degree $m$, allowing the two axis monomials for the valuation index. Apply the unweighted boundaries for $q=1$ and all primes $q<p$. We get $\mathcal H_q T(h,1)=0$ at every nonzero $h$ including the degenerate slopes, since at an interior zero the two other indices are opposite and the two polynomial values cancel. For $q=1$ at $h=\pm1$ this uses the same pair cancellation and the other terms cancel by evenness. Since $m<P$, these are polynomial identities.

As in [the period argument](hecke.md#the-kernel-as-period-polynomials), $\mathcal H_1$ puts $T$ in the even period space of weight $m+2$. The matrix set of $\mathcal H_q$ acting on $T$ is the same positive set as in (122), by the bijection $(a,b,c,e)\mapsto(e,c,b,a)$. The eigenvalues here are $q+q^m$. Modulo the axis polynomial this would give a cusp eigensystem of weight $m+2$ by the same base change and support argument. But these are the eigenvalues of $\theta G_m$ away from $p$. The coefficient recursion through $\lfloor(m+p+1)/12\rfloor<p$ determines the coefficients up to normalization, so the first coefficient of a nonzero cusp eigenform $f$ is nonzero. With this normalization $E_{p-1}f$ and $\theta G_m$ agree through the vanishing bound in weight $m+p+1$, since $E_{p-1}\equiv1\bmod p$. This contradicts the filtration $m+p+1$ of $\theta G_m$, as $0<m<p-1$ and $G_m$ has first coefficient one. Finally a multiple of the axis polynomial has eigenvalues $1+q^{m+1}$. These cannot agree with $q+q^m$ for all primes $q<p$, since otherwise $q^m=1$ for all of them and hence for every element of $\mathbb F_p^\times$. Thus $T=0$.

In particular a successful simultaneous order check gives a **nonzero** row of type [(97)](lifted.md) for each $n\in I_p$. Each long coordinate occurs by taking $s=p-l$, $r=P+m-s$, and its binomial multiplier is nonzero. Interpreting this as a constraint on the points still requires the hypotheses of that calculation.

## Direct computation for the first two operators

Write $k=\lfloor(n-4)/4\rfloor$. Use the $k$ even indices $2\le i<d/2$ for columns and $2\le z<d/2$ for rows. At each $z$ take $q=1$ and $q=2$, in that order. Apply the row and column scalings of (122), so the left matrix in the unscaled monomial basis is
$$
 q^{d-i}\left(\binom iz-\binom i{d-z}\right)+
 q^i\left(\binom{d-i}{d-z}-\binom{d-i}z\right)
              +\mathbf1_{i=z}\begin{cases}-1,&q=1,\\
                         2^i+2^{d-i}-1-2^{d+1},&q=2.
                         \end{cases}
$$
For $q=2$ there are four matrices, two diagonal and two giving the two binomial differences. Up to the common nonzero scaling $-2jt/(4g\,d!)$ of the last column in (124), the right side after row scaling is
$$
 q^d\left(
  \sum_{\substack{0\le u<m\\u\ {\rm even}}}
       q^u B_u\frac{B_{m-u}}{m-u}
             \left(\binom{z+u}u-\binom{d-z+u}u\right)
       +q^m B_m\binom dz(H_z-H_{d-z})\right).                                  \tag{129}
$$
Indeed let $Z=P-z$, $Z'=m+z=N-Z$. For each even $0\le u\le m$ the two powers $u,N-u$ in $F$ give
$$
 -q^u D_{u/2}D_{(m-u)/2}
     \left(\binom{N-u}{Z'}-\binom{N-u}{Z}\right)
$$
before division by $p$. The diagonal substitutions have no terms in this range of exponents. For $u<m$ and $v=Z,Z'$ we have
$$
       \binom{N-u}v/p\equiv (m-u-1)!(v-m+u)!/v!\pmod p
$$
by extracting the single factor $p$ in the numerator. The number of negative residues is even. Multiply by $\binom dz/(4d!)$ and use $1/Z!=-z!$ and $1/Z'!=-(d-z)!$ modulo $p$. At $u=m$ use $\binom{P}v\equiv1-pH_v\bmod p^2$, $H_{P-v}=H_v\bmod p$ and $m!d!=-1\bmod p$. This proves (129).

The [C++ routine](cup.cpp) performs elimination with the last column attached. Its output records $p,n,k$, coefficient rank, the first row number reducing to a pure nonzero right side, and that residue. A row number of zero denotes no such witness. A column reduction is taken before overflow, as each of at most $\lfloor(2^{32}-1-p)/p^2\rfloor$ pivot updates adds less than $p^2$ to an entry initially below $p$. Binomial products use signed 64-bit intermediates. In (129) the endpoint is bounded by $p^4$ and the sum by $p^3$ for the asserted range $p\le12000$.

The [driver](cup.py) finds the irregular indices independently of the table and checks (128) by $\omega(a)\equiv a^{p^2}\bmod p^3$. Its `compare` mode tests the complete augmented matrices against (124) by polynomial substitution and division modulo $p^2$, checking the ranks also with python-flint. All 78,220 entries agree at the 24 irregular pairs with $p\le401$. The `audit` checks the output ranges and order calculation. To reproduce the eliminations regenerate the records. Use assertions throughout.

```sh
c++ -O3 -Wall -Wextra -std=c++17 cup.cpp -o /tmp/fermat-cup
python cup.py compare /tmp/fermat-cup 401
python cup.py run /tmp/fermat-cup 10000 > /tmp/fermat-cup-full.log
python cup.py audit /tmp/fermat-cup-full.log 10000
cmp /tmp/fermat-cup-full.log cup.txt
```

The [records](cup.txt) cover 497 irregular primes and 631 irregular pairs below 10000, with 793,231,124 entries in the augmented matrices. The nonzero residues in (128) after division by $p^2$ range from 4 to 9493 using least positive representatives. Every coefficient matrix has rank $k-1$ and every augmented matrix has rank $k$. In this specific elimination order the first witness always occurs at row $k$. The last observation is empirical and is not needed in the proof.

Subject to review of the arguments and computations, this proves that the symbols of the indicated real cyclotomic units with $p$ inverted generate the full $p$-primary part in this range and have nonzero long coordinates at each irregular index. This calculation uses no conjecture about the Fermat curve.

[Lean](CupTest.lean) checks the abstract obstruction to a Steinberg presentation, the eigenvalue incompatibility, and two scalar identities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/CupTest.lean` from `notes/uniform-fermat/lean`. The inputs from $K$-theory, the local comparison, modular forms and the numerical tests are outside these lemmas.
