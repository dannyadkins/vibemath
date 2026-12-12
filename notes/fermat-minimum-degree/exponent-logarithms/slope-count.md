# Counting possible ramification offsets at a fixed moment

**Research draft.** Use the notation and assumptions of [the ramified slope calculation](slope-moments.md), including the higher equations at regular primes. We require the common coefficients of (81) through $N+1$, and use the explicit (26) for index five from $p=23$. At a fixed regular prime $p\ge17$ the number of distinct offsets $k$ giving the first nonzero moment $N$ satisfies the following bounds.

| $N$ | Offsets |
|---:|---:|
| 4 | at most 7 |
| 6 | at most 26 |
| 8 | at most 58 |

Consequently outside at most **91 offsets** per regular prime, a nonrational unit slope of the indicated type would force a root of multiplicity at least eleven of $D^{d-9}(1+M)^d$ at $m$ where $D=M\partial_M$. Indeed $N$ is even and at least four by [the parity argument](slope-moments.md#the-parity-argument-and-a-further-family-of-constraints), so outside the list it must be at least ten and $d>20$. Use (135). For $p\le 91$ the count of exceptional offsets suffices for this last statement. The estimates concern a necessary condition in a single-cusp case. The geometric, arithmetic and numerical arguments require review.

## A matrix with one variable

Put $N=2K$, $X=d-N$. For $1\le i\le K$, $0\le j<i$ write
$$
 B_{ji}(X)=\frac{B_{2(i-j)}}{2(i-j)}
             \left(\binom{X+2i}{2(i-j)}-1\right).
$$
Let $b$ be the row $(B_{0i})$. Form the square matrix $M$ with entries
$$
 M_{ji}=
 \begin{cases}
 B_{ji}, &j<i,\\
 \sum_{v=3}^{2i}\frac1{X+v}, &j=i,\\
 -h_{2j+1,2i}, &j>i .
 \end{cases}
$$
The lower entries are constants at the given prime, shared by all the possible digits by [(81)](homogeneous.md). In particular $M_{21}=B_{p-3}/6\ne0$ by [(26)](bernoulli.md). One can use that explicit relation for the fifth row even if higher relations were constructed separately. There is no contribution of $h_{2j+1,2j}$ since the symmetric form of weight one is zero.

Except possibly at $n=0$ and $k$ even with $4\le k\le N$, the column $v_i=r_{N-2i}$ is nonzero and satisfies
$$
                      b v=0,\qquad M v=\gamma v
$$
for some $\gamma$. In fact $v_K=r_0\ne0$. For the first equation use (140) at $j=1$ and (141), with $r_N=0$. For the other equations use $2j+1$ in (140), subtracting a scalar from the diagonal to obtain the displayed form. The odd $r$ indices vanish through $N$. The term $E_l$ of (141) vanishes at even $l\le N$ in the indicated cases. The range up to $N+1$ is included by $2N<d$, $k\ge2$ and the center estimate used in (139) for $p\ge17$. For the applications with $K\ge3$ we only need $p>27$ and otherwise the counts are trivial. We count the at most $K-1$ omitted offsets separately.

Thus $X$ is a zero of
$$
    F_K(X)=\det\begin{pmatrix} b\\ bM\\ \vdots\\ bM^{K-1}\end{pmatrix}.
                                                                            \tag{143}
$$
The entries are regular at the required $X$ since $X>0$ and $X+2K=d<p-1$. Define
$$
 W(X)=\prod_{i=1}^{K-1} ((X+2i+1)(X+2i+2))^{i(K-i)},\qquad
 f_K(X)=\frac{W(X) F_K(X)}{X^K(X+2K+1)}.
$$
For $2K+1<p$ this is a polynomial, and its degree when nonzero is bounded by
$$
                        K(K+1)(2K+1)/3-K-1.                                \tag{144}
$$
The two removed factors are nonzero at the offsets of interest. In particular whenever $f_K$ is nonzero, (144) plus $K-1$ bounds the number of offsets. Nonvanishing for arbitrary $K$ with the actual lower entries is open.

## Finite poles

Near $X=-v$, $v=2i+1,2i+2$, put $t=X+v$ and $s=K-i$. Then $tM$ is an integral power series matrix reducing to the projection onto the last $s$ coordinates. It can be block diagonalized over the power series ring by a matrix reducing to the identity. Indeed at each positive order $r$ conjugate by $1+t^r Z$ to remove the off-diagonal blocks of that order. The commutator with the projection acts there by the two signs. The limit gives the desired change, with unit determinant.

After this change the two blocks of $M$ are integral and $1/t$ times the identity plus an integral matrix $A$, respectively. The transformed row $b$ is integral. Expand the determinant along the last $s$ columns. For any choice of row exponents $l$ in this minor expand $(1/t+A)^l$ by the binomial theorem. The powers of $A$ chosen must be distinct to contribute. Thus the pole order is at most the sum of the $s$ largest row exponents less $0+1+\cdots+(s-1)$, or $is$. This proves the pole bound encoded by $W$. Its degree is $K(K+1)(K-1)/3$.

Every entry of $b$ vanishes at zero. At $X=-2K-1$ the last entry of $b$ and all entries above the diagonal in the last column of $M$ vanish by the negative binomial identity. Hence the last basis vector is an eigenvector killed by $b$. This accounts for both divisions.

## The degree at infinity

Stack $b$ above $M$ with row indices starting at zero to get $A$. For a subset $S$ of $j$ columns consider the minor on the first $j$ rows of (143). Its expansion by the product formula for minors is a sum over subsets $T$ of $j-1$ columns, multiplying the corresponding minor on $T$ by
$\det A_{\{0\}\cup T,S}$. Indeed the last $j-1$ rows are obtained from the previous rows by multiplying by $M$. Iterate from the empty set to the full set, and expand each transition by permutations.

An entry from row $i$ to column $l$ has degree at infinity at most $2\max(l-i,0)$. Count the upward crossings of each cut between $a$ and $a+1$, $0\le a<K$. Each transition has at most $r=\min(a+1,K-a)$ such crossings. In two successive transitions of sizes $j$ and $j+1$ there are at most $j+1$ crossings in total. The first uses targets above the cut in the intermediate subset of size $j$, the second sources below it there plus the new zero row. Pair the first $2r-2$ transitions, then use the individual bound $r$. The total at the cut is at most
$$
                 2+4+\cdots+(2r-2)+r(K-2r+2)=(a+1)(K-a).
$$
Summing twice this bound gives $K(K+1)(K+2)/3$, proving (144) after the finite factors.

There is an explicit sufficient test for equality. Put $C_{il}=B_{2(l-i)}/(2(l-i)(2(l-i))!)$ for $l>i$. At each step $1\le j\le K$ take $t=\lfloor j/2\rfloor,\ u=j-t$. Multiply
$$
 (-1)^{tu}\det C_{0,\ldots,u-1\,;\,K-u+1,\ldots,K}
                 \det M_{K-t+1,\ldots,K\,;\,1,\ldots,t} .                    \tag{145}
$$
The product over the steps is the coefficient of the bound in (144).

Indeed at equality every cut with capacity $r$ must attain that capacity at each step starting at $2r-1$. Thus the intermediate subset at size $j$ contains the largest $u$ indices by the cut $a=K-u$. It contains the smallest $t$ by considering the sources required at the next step at cut $a=t$ when $j<K$. When $j=K$ this is automatic. In the transition the sources are $0,\ldots,u-1$ and the last $t$ indices. The cut $a=K-u$ requires all the first group to go to the last $u$ targets. The two blocks contribute exactly (145) since those upper entries use their leading terms and the lower entries are constants. The implied powers of $X$ add to the bound since step $j$ contributes $2u(K-u+1)$ before the finite factors. If the product vanishes, lower coefficients can still give nonvanishing.

## Two small determinants including degeneracies

At $K=2$ use the more explicit [quadratic elimination](slope-moments.md#explicit-linear-coefficients). For $K=3,4$ the bounds in (144) are 24 and 55. We prove nonvanishing even if some factors in (145) vanish. The small primes omitted in the algebra below have fewer admissible offsets than the asserted bounds by $4K<d$.

Write $a,b,c,d,e,f$ for the **strictly lower entries** of $M$ in row order in this calculation only. In particular $a\ne0$. Use just $a,b,c$ at size three. Write $F_i$ for coefficient $i$ of the **polynomial** $f_K$. The following computations are over the rationals before reduction. All identities and unit factors needed are checked by [exact polynomial arithmetic](slope_small.py).

At size three assume $p>27$. The leading coefficient $F_{24}$ is a unit times $b^2$. If $b=0$, the coefficient $F_{22}$ is a unit times $a c^2$. If also $c=0$, $F_{20}$ is a unit times $a^2$. This proves the assertion.

At size four assume $p>59$. Suppose all coefficients vanish.

1. $F_{55}$ is a unit times $d^2(be-cd)$. Modulo $be-cd$ the difference $F_{52}-270 F_{53}$ is a unit times $d^3$. Thus $d=0$.
2. Suppose $e=0$. If $f\ne0$, $F_{49}$ and $F_{48}$ force $b=0$ using the two factors $2320b+15309f^2$ and $46400b+321489f^2$. Then $F_{46}$ forces $c=0$, and $F_{43}$ forces $5a=9f$. Substitution into $F_{41},F_{40},F_{39}$ and removal of powers of $a$ gives three univariate polynomials whose pairwise resultants have gcd a unit. This excludes $f\ne0$.
3. When $d=e=f=0$ the matrix has a last row supported on its diagonal. The vanishing of (143) would give an eigenvector killed by the first row $b$ of the augmented matrix, over an algebraic closure of $\mathbb F_p(X)$. Indeed the common kernel of the Krylov rows is invariant by Cayley–Hamilton. A vector with last coordinate zero is excluded by the size-three result. Otherwise normalize its last coordinate to one. The eigenvalue must be the fourth diagonal entry. At $X=-8$ it has a simple pole, and all the other entries are regular. By solving for the first three coordinates, all three vanish there because the inverse of the top block minus this eigenvalue times the identity vanishes there. But $B_{04}(-8)=-B_8/8\ne0$. This is impossible.
4. Suppose $e\ne0$. The expression $F_{50}-263F_{51}$ is a unit times $be(116b-315e)(116b+945e)$. At $b=0$, $F_{51}$ is a unit times $a^2e^3$. At $b/e=-945/116$, $F_{51}$ forces $a+(b/e)f=0$ and $F_{49}$ then becomes a unit times $e^4$.
5. The last possibility is $b/e=r=315/116$. Put $t=a+rf$. By $F_{51}$ we have $122500e+2523t^2=0$, so $t\ne0$. Substitute $a=A t$, $c=C t$, $f=(1-A)t/r$, $e=-2523 t^2/122500$ and $b=re$. Use the six coefficients 44 through 49, removing the common power of $t$ in each separately. Call the last two $R,P$ in that order. Both are linear in $C,t$ over $\mathbb Q[A]$ and $s=P_t$ is a constant unit. The equations imply
$$
                  D C=H,\qquad D t=V
$$
where $D,H$ are defined by $D C-H=P R_t-Rs$, and $V$ is obtained from $P=0$ by substituting $DC=H$ after multiplication by $D$.

If $D\ne0$, substitute in the remaining four polynomials and clear denominators by powers of $D$. The gcd of the six pairwise resultants of their integer numerators is
$$
           2^{70}5^{14}29^{320}1871^4\,12373^4\,265079^4 .
$$
If $D=0$, use the resultant of the integer numerators of $D,H$, whose absolute value is $2^4\,5\,29^{36}1871\,12373\,265079$. A common finite root implies resultant zero even with possible drops in degree after reduction.

At each of the three remaining primes use the gcd of the four univariate equations after clearing $D$. They are necessary also at $D=0$ since there $H=V=0$ as well and each cleared equation is homogeneous of positive degree in $D,H,V$. The only possible prime-field values of $A$ are respectively $311,12190,8399$. Each has $D=H=0$. Substitute directly in the original equations with $t=-(P-st)/s$ a polynomial in $C$. In each case the remaining four polynomials in $C$ have gcd one. This completes the calculation.

## Checks

Run `python slope_small.py` and `python slope_count.py` with python-flint and assertions enabled. The [first](slope_small.py) builds the small determinants with independent indeterminates in every lower entry, checks all the stated unit comparisons and performs the resultant computations. The [second](slope_count.py) checks polynomiality, both removed factors, the degree bound and the product (145) in 81 test matrices of sizes two through ten. It compares the polynomial evaluation with 11,988 determinants computed at individual arguments. These latter comparisons are tests of the general formula. Neither program presumes that (145) is always nonzero.
