# An injectivity range at one cusp

**Research draft.** Let $p\ge17$ be regular and put $P=p-1$. In a rational logarithm digit $z_{ab}$ as in [the plane argument](plane.md), suppose that for some $1\le d\le(p+4)/3$ we have
$$
 z_{ab}=\begin{cases}
           z_a(b), &1\le a\le d,\\
           0,&a>d,
         \end{cases}
 \qquad z_a\in\mathbb F_p[B],\quad\deg z_a\le d-a .                         \tag{116}
$$
Then **all the polynomials $z_a$ are zero**. Thus the logarithm digit space misses this triangular space of dimension $d(d+1)/2$ except at zero. The range applies to any of the three cusp charts. The proof uses higher [homogeneous relations (81)](homogeneous.md), with a longer range of indices established below. The descent and analytic arguments require independent review.

In the [totally ramified case of the pencil problem](pencil.md#unit-slope) take a point of degree $P$ reducing entirely to the cusp $(0,1,-1)$. As there, let $\mu=x/(y-1)$ have unit residue $m$, $\mu_0=\operatorname{Tr}(\mu)/P$ and normalize $\nu(p)=P$. If $\mu\ne\mu_0$ write $\nu(\mu-\mu_0)=nP+k$ with $1\le k<P$. Then
$$
                             k<P-(p+4)/3.                                  \tag{117}
$$
Indeed (112) gives exactly (116) with $d=P-k$, with $z_d$ a nonzero constant. This is impossible in the stated range, independently of any triple-root calculation. If $\mu=\mu_0$ the point and its conjugates lie on a line of the pencil. Small $k$ are left open by this argument.

## Longer homogeneous relations

Let $r$ be the number of distinct roots of $\ell$ away from $0,1$ in the algebraic closure and $B$ the number of these in the prime field. Then $r=p-3-B$ since precisely the latter roots are double. We claim that the [homogeneous relation (81)](homogeneous.md#removing-the-additive-term) holds for every odd
$$
                3\le j\le \min(p-4,r-2).                                   \tag{118}
$$

In the [plane construction](plane.md#the-local-classes) use $N=p-2-j$. The assumptions are $N\ge2$ and $r>P-N$. The classes (65) are available since the exponent $N-A-B'$ at the moving endpoint is at least two for $A+B'\le N-2$. In (67) the required inequality at $l=N-2$ is precisely $r>P-N$, and decreasing $l$ only increases the margin. Thus (67) holds throughout the new range. For the evaluation against $D_N$, the nonnegative exponent $P-N$ and the congruence through order $N-2$ suffice. The target unit coefficient is at $N+1$ odd, between 3 and $P+1$. The corrections in character $N$ at depth $N+P$ have trivial evaluation at that coefficient. All factorials in the comparison (68)–(69) are still units since $j+2<p$.

Using degree $N+P$ in the two deck differences, as in the homogeneous argument, allows every function of $u$ since $N+P\ge p-3$. The local fitting and two divisions there are unchanged. The odd-index substitution is inductive, so all earlier needed relations are in the same range. Permutation averaging then gives exactly (81). In particular the sufficient lower bound $N\ge g+2$ in the earlier argument can be replaced throughout by these two inequalities.

## Counting enough centers

We need $r\ge2d-1$. This follows from $3B+14\le p$ when $3d\le p+4$. For $p\ge442$ use the [auxiliary polynomial argument](lifted.md#why-reduction-modulo-p-suffices-for-the-degree) with respective partial degrees $54,10,7$ in $X,Y,L$. For $\delta=X(1-X)\partial_X+(X-Y)\partial_L$ impose
$$
                       (\delta^i H)(X,X,0)=0,\qquad 0\le i<53 .
$$
There are at most $53(65+26)=4823$ constraints on $55\cdot11\cdot8=4840$ coefficients. After removing the common power of $Y$, nonvanishing of the substitution $H(x,x^p,\ell(x))$ follows by the same Hermite matrix on the $55\cdot8=440$ terms $x^a\ell(x)^b$ modulo $x^p$. Indeed $x=1-\exp(t)$ gives the exponential basis at 55 distinct nodes with derivatives through order seven. Since $440<p$, the multiplicity bound proves invertibility. The substituted polynomial has degree at most $17p+47$. Its order at every noncuspidal prime-field root is at least 53 by the imposed derivatives. Thus $53B\le17p+47$, implying the desired estimate. For the 79 smaller primes starting at 17, [direct evaluation](cusp_jets.py) gives $r\ge 2\lfloor(p+4)/3\rfloor-1$.

In fact (118) contains all odd $3\le j\le p-O(p^{2/3})$. For an explicit estimate take $m=\lfloor p^{1/3}\rfloor\ge5$ and partial degrees $m^2-1,m-1,m-1$, imposing the same conditions through $i<D=\lfloor2m^2/3\rfloor$. The number of constraints is at most
$$
   D(m^2+m-1)+D(D-1)/2
         <8m^4/9+2m^2(m-1)/3\le m^4 ,
$$
where $6(m-1)\le m^2$ for $m\ge5$. The Hermite count is $m^3\le p$, giving
$$
                B\le\frac{2(m-1)p+m^2-m}{\lfloor2m^2/3\rfloor}.
$$
With the actual count, the upper endpoint of (118) is $p-5-B$.

## Evaluating the matrix at a missing parameter

Use $U=1/u$ and the notation of [(113)](pencil.md#unit-slope). Define
$$
             F_a(U)=a\,\frac{\binom{aU}a}{U}\, z_a(a(U-1)).
$$
These are polynomials of degree at most $d-1$. On $U\ne0,1$ the binomial vanishes at omitted indices exactly as in (113). Therefore
$$
           U^{j-1}W_{-j}(1/U)=\sum_{a=1}^d a^{-j-1}F_a(U).
$$
Use $j=2i-1$ for $0\le i<d$. At $j=-1,1$ the right side vanishes by (63). For $j\ge3$ the range is allowed since $j\le2d-3$, and (81) makes it a combination of the corresponding expressions with even index $l$, $2\le l<j$. A multiplier is a linear combination of
$$
                    (U^2-U+1)^v \big(U(U-1)\big)^b,
                  \qquad 2v+3b=j-l .
$$
The integer $b$ is odd, so every such multiplier **vanishes at $U=0$** and has degree at most $j-l-1\le j-3$.

Move these terms to the left to obtain a polynomial matrix acting on the $F_a$. Each row applied to this vector has degree at most $d-1+\max(0,j-3)<p-2$, by $3d\le p+4$. All $p-2$ permitted arguments are roots, hence these are polynomial identities. The matrix at $U=0$ is
$$
                      \big((a^{-2})^i\big)_{0\le i<d,\ 1\le a\le d}.
$$
It is invertible since $2d<p$. Thus the polynomial matrix has nonzero determinant, giving $F_a=0$ for every $a$. Equivalently one can read the least nonzero coefficient of the vector against this constant matrix. The binomial multiplier is a nonzero polynomial and the affine substitution has nonzero slope, proving (116) forces zero.

## Checks

Run `python cusp_jets.py` and `python plane.py` with python-flint and assertions enabled. The first checks the small-prime center counts, the Vandermonde ranks and 341,265 column and multiplier identities through 79. The second checks the plane algebra in the longer range. [CuspJets.lean](CuspJets.lean) verifies the main polynomial matrix implication on an arbitrary evaluation set, including recovery from the constant matrix, and the numerical inequalities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/CuspJets.lean` from `notes/uniform-fermat/lean`. The descent, center-count construction and identification with geometric digits are manuscript arguments.
