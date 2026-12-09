# Classifying low-degree factors on the Fermat line

Let $p\ge11$ be prime. On $X^p+Y^p+Z^p=0$ intersect the line $X+Y+Z=0$ and remove the cusps and the standard quadratic torsion points. Write $R_p$ for the resulting monic polynomial in the affine coordinate $x$ with $x+(1-x)=1$. Its degree is $p-5$ or $p-7$ according as $p$ is $5$ or $1\bmod6$.

**Computer-assisted theorem, proof draft.** The following list of closed-point degrees on this residual line section is exhaustive in the indicated ranges. At each listed exponent there is exactly one point of the indicated degree.

| Degree over $\mathbb Q$ | All prime exponents giving that degree | Exponents covered |
|---:|---|---|
| 6 | 11, 13 | All |
| 12 | 17, 19 | All |
| 18 | 23 | All |
| 24 | 29, 31 | All |

In particular, at every prime $p\ge29$ each residual point **on the line** has degree at least 24. At every prime $p\ge37$ it is at least 30. The results require no uniform $abc$ hypothesis. They give no lower bound for a point off the line. Irreducibility of $R_p$ for every $p$, and the minimum for the full Fermat curve, remain open in this work.

Helou's invariant $J=(u^2+u+1)^3/(u^2+u)^2$, using the triple $(u,1,-1-u)$, gives a monic invariant polynomial $T_p$ with simple negative real roots. Each rational irreducible factor of degree $d$ corresponds to one rational irreducible factor of degree $6d$ on the line: the six-element fibers are free permutation orbits and the two polynomials have equal numbers of rational factors. The degree-six row is the earlier linear-factor classification. The new tests treat invariant degrees two, three and four for both congruence classes. [Tzermias, §2](https://doi.org/10.4153/CMB-2007-030-7) · [Prior linear-factor proof](fermat-line.pdf)

## An absolute bound on the exponent in this calculation

A residual point of degree at most 24 has $p<10^{22}$. Here are constants for the logarithm estimate used in the [integral-point argument](fermat-line.pdf). Both $x$ and $1-x$ are algebraic integers since $R_p$ and its reflection are monic. Set $L$ equal to the largest logarithm of the ratio of the largest to smallest absolute values in $(x,1-x,-1)$ over all complex embeddings. We have $L>1/20$. Indeed, if $L\le\log(11/10)$, both $|x|$ and $|1-x|$ at every embedding lie between $10/11$ and $11/10$. Using
$$
 x^2-x+1=x(x+\bar x-1)+1-|x|^2,\qquad
 x+\bar x-1=|x|^2-|1-x|^2
$$
makes $|x^2-x+1|$ less than $(11/10)((11/10)^2-(10/11)^2)+(11/10)^2-1<1$ everywhere. This contradicts the nonzero integral norm.

At an embedding realizing $L$ order the three signed coordinates as $A,B,C$ by decreasing modulus. With $\alpha=-B/A$, we have $|1-\alpha^p|=\exp(-pL)$. Also $h(\alpha)\le2L$ by integrality of $x,1-x$ and the height inequalities for quotients, and $|\log\alpha|\le L+\pi$. If $\exp(-pL)\ge1/2$ the claimed bound already holds. Otherwise choose $k\in\mathbb Z$ so that $\Lambda=p\log\alpha-2k\log(-1)$ is the principal logarithm of $\alpha^p$. Then $|2k|\le p+1$ and $0<|\Lambda|\le2\exp(-pL)$. The field of $\alpha$ has degree $D\le24$, and $\alpha\ne1$ because $C\ne0$.

For the Baker–Wüstholz bound take modified heights $65L$ and $4$ for the two logarithms. Indeed these dominate the ordinary heights, the absolute logarithms divided by $D$, and $1/D$. Their two-logarithm constant $18\cdot3!\cdot2^3(32D)^4\log(4D)$ is less than $2\cdot10^{15}$. Thus
$$
 p<20+6\cdot10^{17}\log(2p).
$$
The function $t/\log(2t)$ is increasing for $t\ge2$, and substitution excludes $p\ge10^{22}$. This proof is independent of the coefficients of any candidate factor. [Explicit theorem and height normalization, Theorem 2.1](https://www.dml.cz/bitstream/handle/10338.dmlcz/120521/ActaOstrav_06-1998-1_12.pdf)

## Turning divisibility into simultaneous congruences

Set $p=6r+s$, $s\in\{1,5\}$, and $U_r=(6r+s)T_{6r+s}$. At composite indices use the same unnormalized invariant recurrence, with the following initial data.
$$
\begin{array}{c|ccc}
s&U_0&U_1&U_2\\ \hline
1&0&7&13(J+2)\\
5&5&11(J+1)&17(J^2+5J+1)
\end{array}
$$
The recurrence is
$$
 U_{r+3}=(2J+3)U_{r+2}+(6J-J^2-3)U_{r+1}+U_r.
$$
These seeds agree with the invariant polynomial at the first three prime indices in each class, by a single shift in the first row. The recurrence at subsequent indices is Tzermias's. [Lemma 2.1](https://doi.org/10.4153/CMB-2007-030-7) · [Seed identities in Lean](ModularRecurrence.lean)

A rational factor of $T_p$ is monic integral. Write it as $g=J^d+a_{d-1}J^{d-1}+\cdots+a_1J+b$. Its constant term is positive. When $s=5$ we have $b=1$ since $T_p(0)=1$. When $s=1$ we have $b\mid r$ and the [Newton polygon](invariant-newton.md) gives $b\mid420$ in degree two, $b\mid4620$ in degree three and $b\mid180180$ in degree four. The unit-part congruence in the same note can reduce the lists further. At a ternary contact $d=m_a$, all roots of the factor have positive valuation and its reduction is $J^d$. With $b$ fixed, the remaining $d-1$ coefficients and the index $r$ must solve the $d$ equations $U_r\bmod g=0$.

For each coefficient tuple modulo three, let $S$ be the shift in the recurrence over $\mathbb F_3[J]/g$. The program computes its period $M_0$ by iterating the shift variable $Y$ in the free cubic algebra with characteristic polynomial
$$
 F(Y,J)=Y^3-(2J+3)Y^2-(6J-J^2-3)Y-1.
$$
The initial period calculation stops when $Y^{M_0}=1$. Such a period exists because $Y$ is a unit and the algebra is finite. It also annihilates the matrix shift, by the recurrence. For every lift of these coefficients, $S^{M_0}=I\bmod3$, so $M_e=M_0 3^{e-1}$ is a period modulo $3^e$. At level $e$ enumerate candidate tuples modulo $3^e$ and exponents $r\bmod M_e$. Each lift has exactly three choices per variable. If $s=1$, the necessary divisibility $b\mid r$ gives $r\equiv0\bmod\gcd(b,M_e)$. The initial coprimality test with $3M_0$ is accompanied by a separate exact check of every possible prime exponent dividing $3M_0$.

The shift matrix acts on a fixed integral basis and has entries polynomial in the coefficients of the monic $g$. At a fixed $r$, its value on a lift of the coefficients by $3^e$ is affine in their digits modulo $3^{e+1}$. For $e\ge2$ the exponent digit is simultaneously affine. To see this, if $A,A'$ are the two $M_0$th powers, both are $I\bmod3$ and their difference is $0\bmod3^e$. Cubing improves the latter congruence by one power of three, by expanding at $I$. Iterating gives $A^{3^{e-1}}-A'^{3^{e-1}}=0\bmod3^{2e-1}$. This is $0\bmod3^{e+1}$ for $e\ge2$. The cross terms with the change of the initial vector or of the previous shift value also vanish. Thus $d+1$ evaluations determine all next digits. The program evaluates all lifts directly when $e=1$. The matrix cubing identity used for this gain in precision is checked over an arbitrary ring in [Lean](FactorLifting.lean).

## Dividing out the return at index zero

In the $s=1$ family $U_0=0$ identically. Simply retaining its congruence class creates many false positives. Factor the reduction of $g$ into pairwise coprime primary factors (each includes its full multiplicity). Hensel's factorization gives a unique monic lift $H$ of each such block, as a factor of the actual $g$ over $\mathbb Z_3$, and its coefficients through precision $3^e$ depend only on $g\bmod3^e$. On each block compute its own base period $B$. This divides $M_0$. If $B\mid r$ write $r=Bm$. On this block $S^B=I+3D$ with $D$ integral. In block power-basis coordinates the vector of three initial values is denoted by $v$, and $\ell$ takes its first component. For positive $m$ the necessary vanishing condition becomes
$$
 \frac{U_{Bm}}{3m}
 =\ell\left(\sum_{j\ge1}\frac{3^{j-1}}{j!}
        (m-1)\cdots(m-j+1)D^jv\right)=0 .
$$
This follows from the binomial theorem and $\ell(v)=0$. The coefficients $3^{j-1}/j!$ are integral at three and tend to zero there by Legendre's formula. The [Lean valuation inequality](FactorLifting.lean) supplies a lower bound tending to infinity. Consequently the expression is unchanged modulo $3^{e-1}$ when $m,D,v$ are changed by multiples of $3^{e-1}$. This includes $m=0$ as a residue class. Changing the block coefficients by $3^e$ changes $S^B$ by $3^e$ and $D$ by $3^{e-1}$. Also $m\bmod3^{e-1}$ is fixed by $r\bmod M_e$. This justifies the divided test for all positive integer lifts, including those whose representative exponent is zero.

In code take the positive representative $m'$ of this residue class in $[1,3^{e-1}]$. Test whether $U_{Bm'}$ on the block vanishes modulo $3^{e+v_3(m')}$. To extract the block without explicitly lifting its polynomial, compute the idempotent which is one on that primary block and zero on the others modulo three. In precision $3^k$ its lift is given by taking any representative to the power $3^{k-1}$: in the first component it is $1\bmod3$ and in every other component it is $0\bmod3$. Multiplying by this lifted idempotent detects precisely vanishing on the stated block. All powers are computed in monic polynomial quotients, including at repeated residue factors.

## The quartic with constant term 3465

For $b=3465=9\cdot385$ the [quartic verifier](quartic_cluster.py) eliminates every positive compatible exponent index. Here $9\mid r$. The first two edges at three have total width four and drop two, so this rational quartic, if it exists, must consist of precisely their four roots. Its coefficients below degree four are divisible by three.

Take $\pi^4=3$ and set $U=J/\pi$. For any positive integer $r$ in question write $F(U)=3T_{6r+1}(\pi U)/r$. Its coefficient of $U^m$, after removing $\pi^{m\bmod4}$, is
$$
 A_m(r)=\frac{3^{1+\lfloor m/4\rfloor}}{D_m}
          \binom{2r-1}{2m}\binom{2r+m}{m}.
$$
At $r=0$ use the generalized binomial $\binom{-1}{2m}=1$ for the residue calculation. For genuine positive $r$, the expression vanishes for $m\ge r$. Write $v_m=1+\lfloor m/4\rfloor-v_3(D_m)$. We have $v_m\ge0$ and $v_m-\lfloor\log_3(2m)\rfloor\ge-2$ for $m\ge1$. Below 64 these are direct integer checks. From 64 onward both $\lfloor\log_3(2m)\rfloor$ and $v_3(D_m)\le\lfloor\log_3(3m+2)\rfloor$ are at most $\lfloor m/8\rfloor$: check $3^{\lfloor m/8\rfloor}\ge3m+2$ on $64\le m<72$ and increase by blocks of eight. Thus terms $m\ge8(k+15)$ vanish at precision $3^k$. For $m$ divisible by four the only possible unit coefficient is $A_4$, again by the finite check and the same tail estimate. It is a unit because $9\mid r$, $v_3(D_4)=2$ and the two binomials multiply to one modulo three. Therefore $F\bmod\pi=cU^4$ for $c=A_4\bmod\pi$.

The coefficients $A_m(r)\bmod3^k$ depend only on $r\bmod3^{k+2}$. Indeed changing an integer argument to a binomial of order $j$ by a multiple of $3^e$ changes that binomial by a multiple of $3^{e-\lfloor\log_3 j\rfloor}$ whenever the exponent is positive. This follows from Vandermonde's identity and $i\binom{h}{i}=h\binom{h-1}{i-1}$. It applies at negative arguments as an identity of integer-valued polynomials. Combine it with the lower bound for $v_m$.

The putative monic factor becomes $G=U^4+\sum_{i<4}\pi^i z_iU^i$ after dividing $g(\pi U)$ by three. In particular $z_0=1155$, and $G\bmod\pi=U^4$ since $9\mid b$. For a genuine index its cofactor in $F$ is integral by monic division and is $c\bmod\pi$. Starting with an approximation $G_0$, update by adding $c^{-1}(F\bmod G_0)$ to $G_0$ with any unit lift of $c$. If its coefficient error has valuation at least $j\ge1$ in the uniformizer $\pi$, this gains at least one power of $\pi$. Indeed modulo $G_0$ the remainder is $(G-G_0)$ times the cofactor, which is $c\bmod\pi$; division by the monic $G_0$ preserves the error ideal. This also proves uniqueness at every precision. Congruence modulo $\pi^{4k}$ determines each $z_i\bmod 3^k$ because $0\le i<4$. The code keeps one integer per coefficient after removing the indicated residue power of $\pi$; multiplying two such coefficients carries a factor of three on crossing degree four. It checks the actual remainder at every successful lift.

Start with $r=0\bmod9$ and lift the exponent by its three digits at each stage. Keep a class only if its quartic has constant $z_0=1155\bmod3^k$ and the least positive lift divisible by 385 is within the exponent bound. At $k=42$ the list is empty. Thus the constant 3465 contributes no prime. For the other 143 divisor choices of 180180, the recurrence and primary-block checks above together leave the candidate primes $13,31,73,757$. Their invariant polynomials have irreducible degrees $1,4,11,125$ respectively. In particular $T_{31}=J^4+26J^3+99J^2+66J+5$.

## Fast evaluation and the final finite check

For reproducibility the verifier accelerates exponentiation in the rank-$3d$ algebra with a scalar polynomial annihilator. In the variable $J$ the cubic equation of $Y$ is $uJ^2+vJ+w$, where $u=Y$, $v=-2Y^2-6Y$ and $w=(Y-1)^3$. Use the resultant with $g=\sum c_iJ^i$. Writing $s_0=2$, $s_1=-v$, $s_n=-vs_{n-1}-uws_{n-2}$ gives
$$
 P(Y)=\sum_i c_i^2 w^iu^{d-i}
      +\sum_{i<j} c_i c_j w^i u^{d-j}s_{j-i}.
$$
Indeed expand $u^d g(\alpha)g(\beta)$ for the two generic roots of $uJ^2+vJ+w$. This is a polynomial identity, hence valid after every specialization. The resultant identity makes $P$ vanish on $Y$ in the algebra; it is monic of degree $3d$. Reduce $Y^r$ modulo $P$ and apply the resulting coefficients to the first $3d$ recurrence values. [Lean checks on the resultant and valuation identities](FactorLifting.lean)

Once the period exceeds $10^{22}$, a residue class contains at most one nonnegative index in the exponent range. Every retained small index is handled by exact factorization over $\mathbb Z$, as are the prime divisors set aside in the initial coprimality tests. Larger candidates are lifted further until their least nonnegative index exceeds the bound. The code requires all classes to terminate and reconstructs every polynomial factored in the final check. At the positive cases $T_p$ itself has the indicated degree and is irreducible. The global arguments and their connection to these exhaustive finite tests are manuscript proofs pending independent review.

Run these commands with python-flint installed. Each command checks its full exponent class.

~~~sh
python small_factors.py 1 2
python small_factors.py 5 2
python small_factors.py 1 3
python small_factors.py 5 3
python small_factors.py 5 4
python small_factors.py 1 4
python invariant_newton.py
~~~

In the pinned project under ../thirteen/lean, run the following.

~~~sh
lake env lean ../../mirimanoff/FactorLifting.lean
~~~
