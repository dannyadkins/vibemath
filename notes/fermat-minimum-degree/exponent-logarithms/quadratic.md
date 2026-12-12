# A tame symbol correction for the quadratic character

**Research draft.** The three families used for [the global unit matrix](lifted.md) missed a direction at $(p,n)=(139,70),(211,106),(283,142)$. In each case the missing row has $m=n=(p+1)/2$. Here are extra symbols at 5 and 7 that determine the missing entries. Using them, the computed matrix has kernel dimension two at every prime from 11 through 293, even before imposing (95) or the orbit conditions. This is a finite rank calculation. It needs independent checking, especially the arithmetic comparison and the local correction.

## The auxiliary symbols

Take $p=2g+1\equiv3\bmod4$, $m=g+1$, and an auxiliary prime $q=5$ or $7$ which is a square modulo $p$. Assume the hypotheses for (96). Use the notation of [the coordinate argument](full.md) and put $\eta=\zeta+\zeta^{-1}$ and $d=(q-1)/2$. Write
$$
 F_5(z)=z^2+z-1,\qquad F_7(z)=z^3+z^2-2z-1 .
$$
For $z=\eta$ or $-\eta$ take
$$
             x=\frac{(z-2)^d}{F_q(z)},\qquad
             y=1-x=q\,\frac{(z-1)^{d-1}}{F_q(z)} .
$$
The difference identity follows by expansion. Both $x,y/q$ are real $p$-units. Indeed $F_q(t+t^{-1})=t^{-d}(t^q-1)/(t-1)$, with $t=\zeta$ or $-\zeta$. For $x$ this gives $(t-1)^q/(t^q-1)$. Also $\eta-1$ is a sixth cyclotomic factor divided by $\zeta$, while $\eta+1$ uses the third factor.

For $i=2,4,\ldots,P-2$ put $D_i=1$ for $\eta$ and $D_i=2^i-1$ for $-\eta$, and respectively $H_i=(2^i-1)(3^i-1)$ and $H_i=3^i-1$. The coordinates on $e_i$ are
$$
   X_i=(q-q^i)D_i/2,\qquad
   Y_i=((d-1)H_i-(q^i-1)D_i)/2 .
$$
Indeed $1+\zeta=(1-\zeta^2)/(1-\zeta)$, and $e_i=2C_i$. At coordinate zero (valuation divided by two) we have $X_0=d$ for $z=\eta$ and zero for $-\eta$, and $Y_0=0$ throughout.

## The needed correction

Write $\omega$ for the Teichmüller lift. The exact character-$m$ projection of $x$, in additive notation in the tensor product with $\mathbb Z_p$, is
$$
       \langle m\rangle x=(q-\omega(q)^m)\widetilde D_m C_m=p\,t_m ,
$$
where $\widetilde D_m$ uses $\omega(2)^m$. Since $q$ is a square modulo $p$, $\omega(q)^m=\omega(q)$. We work with the target $V=\langle m\rangle(x\wedge(y/q))$. For $A_0=\langle m\rangle[x]$ we have
$$
                  \partial A_0=V+p(t_m\wedge q).
$$
The tame symbol of $t_m\wedge q$ at each prime above $q$ belongs to $\mu_p$ by this equality and the trivial tame symbols of $V$. It is the residue of $t_m$ in the $p$-primary group. To use (57) we must take
$$
                   \Gamma=-t_m\wedge q+\zeta\wedge a
$$
with $v_{\mathfrak q}(a)$ equal modulo $p$ to that residue's discrete logarithm to base $\zeta$ at every $\mathfrak q\mid q$, and with zero valuations elsewhere away from $p$. This makes $\Gamma$ have trivial tame symbols without changing $p\Gamma$.

For the local calculation take $\mathcal R_m[x]$ to mean $([m]\mathcal D(x)-\widehat W(x,y))/p\bmod p$. Since $q$ has zero positive log coefficients and zero $p$-adic valuation, $\widehat W(x,y)=\widehat W(V)$ and $W_m(t_m,q)=0$. The [calculation for a torsion wedge](full.md#right-side-of-the-comparison) gives
$$
                   \mathcal R_m(V)=\mathcal R_m[x]-l_g(a)/m .                \tag{99}
$$
In computing the local term by [formula (13)](ninth.md#computing-the-analytic-function), use the actual $y$ including $q$. Take $L$ from $x/T^{X_0}$ and include $X_0 M_{g+j}(1/(g+j)-1/j)$ for $j=m/2$ by the [valuation calculation](derivative.md#a-third-family-of-global-symbols). This correction is linear in $X_0$ by the term $X_0\,dT/T$ in $d\log x$. The constants of these two unit series are $1/q,1$ for $\eta$ and $4^d,-q3^{d-1}$ for $-\eta$.

## Computing the residue and the lift

Take
$$
              \tau=\sum_{i=1}^{p-1}\left(\frac{i}{p}\right)\zeta^i .
$$
Then $\tau^2=-p$ by additive orthogonality. Indeed $\bar\tau=-\tau$ and $\tau\bar\tau=p$ by putting $i=uj$ in the double sum. The first nonzero coefficient of $\tau$ is $-1/g!$ at $\pi^g$: use $\zeta=\exp(\pi)$ truncated through degree $g$ at the required precision, then sum the powers $i^{g+k}$ for $0\le k\le g$.

Take positive integers $A,B,h$ with $q\nmid AB$, $p\nmid Ah$ and $A^2+pB^2=4q^h$. Let $\mathfrak q$ be any prime at which $\tau=-A/B$ in the residue field. Write $f=\operatorname{ord}_p(q)$ and $z_0$ for the reduction of $\zeta$. In $\mathbb F_{q^f}$ compute
$$
 z_0^\delta=
 \left(\prod_{i=1}^{p-1}(1-z_0^i)^{-i^{-m}}\right)^{(q^f-1)/p\ \cdot\ q/f} .
$$
The inner exponents and $q/f$ are read modulo $p$ since the first powering by $(q^f-1)/p$ lands in $\mu_p$. This gives the residue of $t_m$ for the positive choice of $\eta$. In fact $1/P=-1\bmod p$ in the projector, and
$$
 \frac{q-\omega(q)}{q^f-1}
                =\left(\sum_{i=0}^{f-1}q^{f-1-i}\omega(q)^i\right)^{-1}
                \equiv q/f\bmod p .
$$
For the negative choice multiply $\delta$ by $D_m$. Under moving the prime by $\sigma_i$ the exponent changes by $\omega(i)^{1-m}$, the quadratic character. The sign is therefore determined by the reduction of $\tau$.

With $\delta$ now appropriate to the choice of sign, take
$$
                a=\left(\frac{A+B\tau}{A-B\tau}\right)^{\delta/h}.
$$
The norm equation and $q\nmid AB$ give valuations $\pm h$ for the ratio at primes over $q$, with the positive sign at the chosen prime. There are no other valuations: at odd primes this follows by the norm and at 2 by integrality of $(A+B\tau)/2$ (the two coefficients have the same parity) and its odd norm. The leading term of the log of the ratio is $2B\tau/A$. Higher terms have valuation greater than $g$, including any denominator loss. Thus the term **added** to the local computation in (99) is
$$
                             \frac{2\delta B}{h m A g!} .                    \tag{100}
$$

## Checks

Run `python quadratic.py` with python-flint and assertions enabled. The [program](quadratic.py) checks both signs where it finds a norm witness with $h\le16$ for these auxiliary primes at primes $19\le p<300$ congruent to three modulo four. It checks that the regulator column does not increase rank. It adds 60 symbols in this test. At the three primes with an increase in boundary rank the numbers for the positive sign are

| $p$ | $q$ | $h$ | $A$ | $B$ | $\delta$ | (100) |
|---:|---:|---:|---:|---:|---:|---:|
| 139 | 5 | 3 | 19 | 1 | 58 | 126 |
| 139 | 7 | 3 | 11 | 3 | 72 | 102 |
| 211 | 5 | 3 | 17 | 1 | 198 | 90 |
| 283 | 7 | 3 | 33 | 1 | 274 | 154 |

It then repeats the test of [the global matrix](lifted.md) for all 58 primes from 11 through 293 using the extra symbols at these three primes. All 3,926 rows are present. At every prime the matrix on the $g-1$ global unit coordinates has rank $g-3$ and both control vectors are in its kernel. Imposing (95) on the nonstandard geometric orbits leaves just the line. These primes were already covered in [the finite minimum arguments](README.md), so this strengthens the evidence for the rank conjecture without increasing the number of proposed minima.

[Quadratic.lean](Quadratic.lean) checks the two polynomial identities, norm expansion, linearization, geometric sum, final sign calculation and the four norm witnesses in the table. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Quadratic.lean` from `notes/uniform-fermat/lean`. The tame-symbol argument and numerical matrix computations remain outside Lean.
