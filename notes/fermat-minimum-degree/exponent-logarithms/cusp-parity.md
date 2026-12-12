# Odd derivatives at the excluded cusps

**Research draft.** Let $p\ge11$ be regular. On $X^p+Y^p+Z^p=0$ call the three rational cusps and the two sixth-root points standard. Let $d\le p-2$.

1. Suppose all reductions of a noncuspidal closed point of degree $d$ are at the two sixth roots. If
$$
                        p\le64012\quad\text{or}\quad d\le48009,              \tag{189}
$$
   its Galois orbit contains all its coordinate permutations. Outside the standard pair its field has an $S_3$ subgroup of automorphisms and its degree is divisible by six.
2. Over a number field of degree $d$ with **one place above $p$**, under (189) a nonstandard point requires ramification index divisible by three and even residue degree. In particular this excludes a single unramified place of arbitrary residue degree in the indicated range.
3. In [the comparison with standard centers (176)](edge-gcd.md), the bounds $p\le48005$ or $h\le16001$ can be replaced by $p\le48016$ or $h\le16004$. Thus the one-place exclusion there extends to $p\le48016$ or $d\le32009$ without a bound on ramification.

The symmetry assertion differs from exclusion. The argument leaves one component of the logarithm digit unconstrained by the odd derivatives. This component is fixed by all permutations and can occur in the comparison with the centers. The new tests do not give the general minimum. The arithmetic and analytic inputs and the new argument require independent review.

## Two polynomial descriptions

We need only treat $p\equiv5\bmod6$ above 48005, by [the preceding result](edge-gcd.md). Work with a first nonzero logarithm digit on the sixth-root pair, over the quadratic residue field, with at most $h$ columns on either side, $2h\le p-3$. We also allow a digit after all cusp coefficients have been proved zero by (180). The parameters are
$$
  w^2-w+1=0,\qquad w'=1-w=w^p,\qquad
  \delta=w-w',\qquad Z=(u-w')/(u-w).
$$
Take $a_r,b_r$ to be the coefficients in [the normalization (72)](obstruction.md#changing-the-parameter). If $s,R$ are the least and greatest occupied indices on either side, the [common divisor test](edge-gcd.md#a-necessary-common-divisor) gives
$$
                     16001\le s\le R<h,\qquad 2R+s+3\le p .                  \tag{190}
$$
For the last inequality put the greatest index $R$ on the reflected side and use the least index of its matching direct block, at least $s$, in the first-power comparison at $t=1$.

Recall that $3G''=1-(G')^3$, $G(0)=G'(0)=0$, and use $\Phi_e$ of (71). For the moment $W_{-j}$ with $-1\le j\le s$ take the normalized polynomial
$$
 F_j(Z)=\sum_r\left(a_r Z^r\Phi_{r-j}(Z)
           +(-1)^{1+j} b_r Z^{p+j-r}\Phi_{r-j}(1/Z)\right).
$$
Here negative exponents in (72) have been increased by $p+1$. This notation includes the row normalization, unlike the notation for $F_j$ in the general pole counts.

There is also a bivariate description. Define
$$
 P_c(T)=\sum_{r=s}^R c_r\frac{T^{p-r}}{(p-r)!},\qquad
 \mathcal F(X,Y)=P_a(Y+G(X))+P_b(-X+G(-Y)).
$$
With $n=i-j$ and $m=p-i$ between zero and $p-1$,
$$
                [Z^i]F_j=n!\,m!\,[X^n Y^m]\mathcal F.                       \tag{191}
$$
Indeed in the first summand put $i=r+k$. The binomial expansion gives $[X^{r-j+k}]G^k/(k!\,m!)$ times $a_r$. In the second put $i=p+j-r-k$, interchanging the two exponents. The sign is $(-1)^{p-j}$. No term at degree $p-j$ lies outside this range since $k\le r-j$ and $2(r-j)<p$. Thus the four original zero rows correspond to missing homogeneous degrees $p+1,p,p-1,p-3$.

## Recovering odd rows at the three omitted parameters

By (190), $s\le (p-1)/2-3$. Use [the homogeneous equations (81)](homogeneous.md) for every odd $3\le j\le s$. After normalization each multiplier of $F_l$ on the right is a combination of
$$
                  (-3Z)^a(1-Z^3)^b,\qquad 2a+3b=j-l,\quad b\text{ odd},
$$
where $2\le l<j$ is even. Its degree is at most $j-l$. Every power in the resulting relation lies between $s$ and $p$. Indeed for a shift $0\le t\le j-l$ and a column power $0\le i\le r-l$ the exponents are
$$
                     r+i+t,\qquad p+l-r-i+t .
$$
Apply (190) and $j\le s$. The second exponent is strictly greater than $s$. This also applies on the left with $l=j,t=0$.

The relation vanishes on the allowed $(p+1)$st roots of unity. The first three coefficients are zero, so the [period-three argument](obstruction.md#removing-the-excluded-parameters) makes it a polynomial identity. If $s$ were odd, the row $j=s$ at power $s$ would force $a_s=0$ since only its $\Phi_0$ could contribute. Interchanging sides gives $b_s=0$ too. Hence $s$ is **even**. At every $\xi^3=1$ the multipliers vanish. Together with the two original rows this yields
$$
                F_j(\xi)=0\qquad(j=-1,1,3,\ldots,s-1).                       \tag{192}
$$

Use the support $i\equiv r-j\bmod3$ of $\Phi_{r-j}$. After multiplying (192) by $\xi^j$, the phase of the direct term is $\xi^{2r}$, and that of the reflected term is $\xi^{-1-2r}$. Both have positive sign for odd $j$. The three evaluations give three separate equations by Fourier inversion. For $d'=0,1,2$ put
$$
        c_r=\mathbf1_{2r\equiv d'}a_r+\mathbf1_{-1-2r\equiv d'}b_r
                 \qquad(\text{congruences modulo three}).
$$
For each choice we get
$$
                       \sum_r c_r\Phi_{r-j}(1)=0
                        \qquad(j=-1,1,3,\ldots,s-1).                        \tag{193}
$$

## A rational function and its reflection

Let $D_x=x(1-x)\partial_x$. For $e\ge1$ in use, expansion of (71) at $u=\infty$ gives
$$
                    \delta(-\delta)^e\Phi_e(1)=(D_x^e x)|_{x=w}.
$$
In fact $B_0=(x-x^p)/(u-x)$, and the operator in (23) begins with $D_x/u$. The first differentiation kills $x^p$. On the other side $Z-1$ begins with $\delta/u$.

Suppose for some phase the coefficients $c_r$ are not all zero. Use $v$ with $x=x(v)=wv/(w'+wv)$, so $x(1)=w$ and $D_x$ becomes $\theta=v\partial_v$. Form the rational function
$$
             L(v)=\sum_{r=s}^R c_r(-\delta)^{-r}\theta^{r-s}x(v).
$$
Then (193) says
$$
                    (\theta^i L)(1)=0,\qquad i=1,3,\ldots,s+1 .
$$
Set $J(v)=L(v)-L(1/v)$. Under inversion $\theta$ changes sign. Hence $(\theta^iJ)(1)=0$ for **all** $0\le i\le s+2$, including the even orders automatically. The ordinary Taylor coefficients vanish to the same precision since $s+2<p$ and the triangular diagonal at order $i$ is $i!$. Thus $J$ vanishes to order at least $s+3$ at one. It also vanishes at minus one.

On the other hand $L$ is regular at zero and infinity with its only pole at $-w'/w=w$. If $r_0$ is the last nonzero index of $c$, the order there is exactly $r_0-s+1$, since $\theta$ raises each pole order by one with unit leading factor in this range. The reflected pole is at $w'\ne w$. Consequently $J$ is nonzero, is regular at both $1$ and $-1$, and has total pole order at most $2(R-s+1)$. This proves
$$
                  s+4\le 2(R-s+1),\qquad p\ge4s+5 .                          \tag{194}
$$
Together with $s\ge16002$ this gives $p\ge64013$ and $R+1\ge24005$.

## What the missing component means

If (194) fails then every $c_r$ for every phase is zero. The two phases agree only for $r\equiv2\bmod3$. Therefore
$$
                a_r=b_r=0\ \ (r\not\equiv2\bmod3),\qquad b_r=-a_r .          \tag{195}
$$
In this case $s\ge16004$ by parity. All surviving indices are in one matching block. Using $k_1(s)=3$ in (177) gives $p\ge 2R+s+5\ge48017$. This proves the rank improvement in assertion 3, since in the other case (194) already gives stronger bounds. Apply [the same comparison with the centers](edge-gcd.md#deducing-the-field-statement).

We check that (195) means permutation invariance of the digit. In the notation of [the binomial columns (109)](rigidity.md#the-first-differing-digit), with positive $a,b,c$ summing to $p$, the raw digit is
$$
 \sum_r\left(A_r w^a(w')^b(a+w'c)^r
             +B_r (w')^a w^b(a+wc)^r\right),\qquad
             a_r=(-\delta)^r A_r,\quad b_r=\delta^r B_r .
$$
The scalings follow from $u-w'=\delta Z/(Z-1)$, $u-w=\delta/(Z-1)$ in (72). These columns are independent before applying the moment equations. Indeed at $b=1$ they are $w^a$ and $(w')^a$ times polynomials of degree at most $R$ in $a$ with unit leading changes of basis. The first $2R+2\le p-2$ consecutive values determine both polynomials. To see this apply the shift minus $w'$ a total of $R+1$ times. It kills the second sequence and acts invertibly on the polynomial factor of the first by triangularity with diagonal $w-w'$. The remaining $R+1$ consecutive zeros kill that polynomial, and then the second vanishes as well.

In [the signed permutation rule](homogeneous.md#permutations) the coordinates are $(-1)^c$ times this raw digit, with an additional sign for odd permutations. Interchanging $a,b$ replaces the normalized pair by $(-b_r,-a_r)$, using $b+w'c=-(a+wc)$. Under $(a,b,c)\mapsto(b,c,a)$ the signed first exponential has ratio $-w$ and its linear factor has the same ratio. Indeed $w'=w^{-1}$, $p\equiv5\bmod6$ and $b+w'a=-w(a+w'c)$. The second ratio is the conjugate. Thus both terms are unchanged for $r\equiv2\bmod3$. This establishes invariance under (195).

If a transposition changes the orbit divisor in assertion 1, compare the divisor with its transposed image. The two reductions agree by symmetry, and we can use [(108)–(109)](rigidity.md#the-first-differing-digit) since there are no cusp terms and $h=d/2\le(p-3)/2$. The first differing digit is nonzero by triangularity and the independence just proved. It changes sign under that transposition by linearity of the logarithm and the signed permutation rule. Thus (195) is impossible in odd characteristic. We must have (194), contradicting (189). Every transposition therefore fixes the orbit. The [free action argument](orbit-lift.md#consequences-for-the-point-field) gives the field and degree assertions.

Finally let $K$ have a single place above $p$, and suppose there is a nonstandard point. Its point field $F\subseteq K$ also has a single place above $p$. By [the one-place reduction argument](edge-gcd.md#deducing-the-field-statement) all reductions are on the nonsplit pair. Assertion 1 applies to $F$ since $[F:\mathbb Q]\le d$. Its $S_3$ acts faithfully on the completion at the unique place. The induced residue action is cyclic, so its commutator subgroup of order three acts trivially on the residue field. This subgroup fixes the maximal unramified subfield pointwise, by uniqueness of Teichmüller lifts. By the fixed field theorem three divides the ramification index, and the residue degree is even by the nonsplit pair. Both divisibilities persist up the tower to $K$.

## Verification

Run `python cusp_parity.py` with python-flint and assertions enabled. The [program](cusp_parity.py) checks (191) on 2,880 coefficients from random vectors with fixed seeds at nine primes through 113. It checks the three phases and the derivative formula separately, the cycle weights, and 34,734 evaluations in the two original binomial charts. [CuspParity.lean](CuspParity.lean) verifies the degree bounds, shift range, phases, numerical consequences of the pole count, bidegree arithmetic and scalar permutation identities. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/CuspParity.lean` from `notes/uniform-fermat/lean`. These checks leave the descent, the analytic and rational function arguments, the transformation of digits and the field consequences outside Lean.
