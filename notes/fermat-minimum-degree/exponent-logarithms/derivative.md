# Differentiating the descent equations in the quotient parameter

**Research draft.** This gives a proposed sequence of necessary equations on specialization multiplicities. It uses the local and global comparisons in [the fourth descent](ninth.md) and [the higher kernels](higher.md). The proof needs independent verification. The geometric rank tests at the end are finite experiments.

## Statement

Let $p\ge47$ be regular, $P=p-1=2g$ and $8\le N\le g-3$. Use $K,F,\pi,\Delta$ and the character and log conventions of [the fourth descent](ninth.md#statement-and-conventions). Use the rational divisor of degree at most $p-2$ and the integral logarithm digit of [the residue test](residue-test.md). Let $R_n(U)$ be the sum of [the polynomials (34)](primitive.md#removal-of-the-poles) for its noncuspidal specialization orbits with their multiplicities, including the standard pair. The permutations preserve these multiplicities by [cyclotomic descent](../cyclotomic-reduction/exponent-orbits.md). The cusps give zero. Write $b_i,d_i$ as in [(33)](primitive.md#a-diagonal-identity), with $b_i=0$ outside the odd indices $i\ge3$. Assume we have at least $N-1$ wild quotients with distinct $u=1/(1+r)$.

For even $a$ between $2$ and $P-2$ let $V_a$ be the global real unit class of character $-a$ with log coefficient one at $P-a$. Write $\chi_a$ for its Kummer character. For $i+j=n$ even with $i,j$ odd and at least three, put $a=i-1,\ b=j-1,\ m=P-a-b$. Assume there is a linear combination $\Xi_{i,j}$ of real global symbols in character $m$ with boundary $V_a\wedge V_b$ modulo $p$, using $p$-units for both entries. For the constants below take $\Xi_{j,i}=-\Xi_{i,j}$, with zero for the diagonal. Use the regulator $\mathcal R_m$ of [the local comparison](ninth.md#a-comparison-on-the-real-local-field). Then for even $8\le n\le N$ the proposed equations are
$$
 \begin{aligned}
 R_n'(0)&=\sum_{\substack{i+j=n\\i,j\ge3\ {\rm odd}}}
                b_i'(0)\, C(i-1,j-1)\,R_j(0),\\
 C(a,b)&=m/2-(P-a)+m\mathcal R_m(\Xi_{i,j}).
 \end{aligned}                                                               \tag{37}
$$
Here $b_i'(0)=-B_{p-i}/i$ and $C(a,b)+C(b,a)=1$ in $\mathbb F_p$. The parameter zero is outside the actual family. The point of interpolation is that the action on the torsion becomes trivial there, so one derivative needs only the length-two comparison.

## The Jacobi sum action

Use $e_l$ of [the two unit families](irregular-four.md#two-families-of-symbols). For even $2\le l\le P-2$ its log coefficient is
$$
                     s_l=\frac{2B_l}{l\,l!}.
$$
Indeed expand the log of $(2-\zeta^a-\zeta^{-a})/(2-\zeta-\zeta^{-1})$ by using the square of $\sinh(az/2)/\sinh(z/2)$. The derivative of $\log(\sinh(z/2)/(z/2))$ has coefficient $B_l/l!$ at $z^{l-1}$. The quotient after removal of $a^2$ is a principal unit of depth at least two, so terms with logarithmic denominators divisible by $p$ do not affect this range. For the substitution use $z=\log(1+(\zeta-1))$ **formally truncated** before degree $P$. It is $\pi$ modulo $\pi^P$ by character one and the leading coefficient. Equivalently first cancel the two powers of $\zeta-1$ in the quotient and then expand the resulting unit through degree $P-2$. Thus $V_a=e_{P-a}/s_{P-a}$ exists and is unique by regularity and the unit rank.

Write $\rho_r$ for the action on the rank-one cyclotomic Tate module as in [(15)](higher.md#the-galois-action). For $\sigma\in G_K$,
$$
 \log\rho_r(\sigma)=
        -\sum_{\substack{3\le i\le N\\i\ {\rm odd}}}
           b_i(u)\chi_{i-1}(\sigma)(\pi/u)^i
                \pmod{\pi^{N+1}}.                                           \tag{38}
$$
All logarithms of actions here are truncated. To prove this identity of characters it suffices by Chebotarev to check Frobenius at primes of residue degree one away from $p$. Indeed the relevant finite quotient over $K$ is abelian and the primes of larger residue degree have density zero in $K$.

At such a prime of norm $q$ write $l(x)$ for the power digit defined by $x^{(q-1)/p}=\bar\zeta^{l(x)}$. Work in total degree at most $N$ over $\mathbb F_p$ and set
$$
       J(A,B)=-\sum_{x\ne0,1}\exp(A l(x)+B l(1-x)),\qquad L=\log J.
$$
Here $J(A,0)=J(0,A)=1$ since every digit occurs equally often on $\mathbb F_q^\times$ and the sums of powers vanish through degree $N$. We have
$$
             J(A,B)J(A+B,C)=J(A,B+C)J(B,C).
$$
In fact the first product sums the weights of triples of nonzero elements of sum one with the first two having nonzero sum. The omitted terms sum to zero since $l(-1)=0$ and the digit sum of exponentials vanishes. Grouping the last two gives the other side. Taking the log and differentiating in $C$ at zero shows that in degree $i\ge2$, $L_i$ is the coefficient of $A^{i-1}B$ times $((A+B)^i-A^i-B^i)/i$.

Even terms vanish by the multiplier and Rosati argument of (15) after substitution $A=\pi,B=r\pi$. In odd degree $i\ge3$ the required mixed coefficient is
$$
 -\frac{1}{(i-1)!}\sum_{a=1}^{p-1}a^{i-1}l(1-\bar\zeta^a)
       =\frac{s_{p-i}}{2(i-1)!}\chi_{i-1}({\rm Frob})
       =\frac{B_{p-i}}{i}\chi_{i-1}({\rm Frob}).
$$
For the first expression differentiate $J$ at $B=0$. The product of $1-x$ for $l(x)=a\ne0$ is $1-\bar\zeta^a$. Pair $a$ with $-a$ and use the expansion of the real units defining $e_l$. Only $l=p-i$ survives, with power sum $-1$. The last equality uses $(p-i)!(i-1)!=-1\bmod p$. The Frobenius trace computation of [(16)](higher.md#the-galois-action) identifies the substituted $J$ with $\rho_r({\rm Frob})$. This proves (38).


## Two input series and the grading

Use the [projected classes](README.md#local-classes-with-prescribed-leading-logarithms) $Y_k$ for $2\le k\le N-1$. Use a common unramified trace and a common endpoint normalization. There is a harmless modification for the longer range. With $h_k=g-k-1$, take the endpoints $Y=\lambda\pi^{h_k}s_0$ in the analytic disk, for all Teichmüller units $\lambda$ of $\mathbb Q_p$. Average their differences from zero with coefficients $\lambda^{-1}/P$ in the completion. The linear term stays fixed. All remaining terms have indices $l\ge p$ congruent to one modulo $P$. The valuations in the logarithm of an analytic unit are at least
$$
                l h_k-Pv_p(l)\ge l(h_k-1)+1>P+1 ,
$$
since $h_k\ge3$. In the abelian logarithm the same averaging leaves the prescribed leading digits unchanged. The first descent at index three also keeps its leading digit.

Use the two cases in the table. The integer $k$ is the negative of the power-class character index of the divided point. The cochain at position $n$ pairs with $T_{n-k}$ for $n\ge k+1$, using [the compatible torsion generators](higher.md#notation-and-hypotheses).

| $k$ | Input series $Z(U,T)$ | Global point in the completed module modulo the needed powers |
|---:|:---|:---|
| 2 | $\sum_{n\ge3} d_n(U)T^n$ | A nonzero multiple of $T_3$ |
| 4 | $\sum_{n\ge5} R_n(U)T^n$ | The original rational class divided in the free quotient |

Here $d_n$ is from [the diagonal identity](primitive.md#a-diagonal-identity). The input series records the digit after applying the binomial normalization. To check this, write $z'$ for its original interpolation coordinates. In the first case use the digit of the deep local direction. By (29) and (33), $F_D(uT)/H(uT)$ is a nonzero scalar times $\sum_{n\ge3}d_n(u)T^n$ through degree $N$. In the second case take the digit of the rational logarithm after subtracting the deep direction to kill its index two. By (27), (32) and (34) its corresponding quotient of series is $-u\sum R_n(u)T^n$. Thus in each case the original series $F_z(uT)$ is a common nonzero scalar times $H(uT)Z(u,T)$.

For clarity, in the first case multiplication of $L$ by $p$ and division at $P+2$ in the free module leaves depth at least $g-3$. Thus $\sum_{j=k}^{N-1} z'_j\pi^{j-k}Y_j$ is torsion modulo $\pi^{N-k}$ up to common normalization. Its character is $-2$, and its first evaluation is nonzero by (28)–(30). It therefore gives the stated torsion line. In the second case let $E$ be the global degree-zero class on the quotient, with the [integral logarithm](residue-test.md#passing-from-residue-classes-to-the-logarithm-digit). The digit after subtraction starts at index four. The removed direction has depth at least $g-1$ before division, so $pE$ can be divided at $P+4$ globally in the free quotient by regularity. As in [the two-step test](six.md#applying-the-descent), lift in character $-4$. The same combination with $k=4$ gives its reduction modulo $\pi^{N-k}$ up to a scalar. Indeed the removed direction now has depth at least $g-5\ge N-k$, omitted higher digits have depth at least $N-k$, and lower coefficients gain a whole period. These comparisons are in the completed modules. In lifting an error from the free quotient, project at the indicated character. The only possible torsion change in the first case is accounted for by taking the actual multiple represented by the combination.

For each divided class take the Kummer cochains of [the higher comparison](higher.md#global-evaluation-and-the-quadratic-term), using a complement for $\Delta$ so that the lift for $p$-division respects its character. Such a lift is obtained by averaging, since $|\Delta|$ is invertible modulo $p$. More explicitly one can choose representatives modulo $p$ in the completed module and work in the finite extension generated by the $p$-torsion and divisions of the finitely many classes and their conjugates. The group above $K$ is a $p$-group, and one takes a complement in the decomposition group at $p$, which maps onto $\Delta$. Project the restricted cocycle to the required eigencharacter by averaging its conjugates. This does not change the cohomology class. At all elements fixing $T_{n-k}$ a change by a coboundary leaves its pairing with that torsion point unchanged.

Scale the cochains at position $n$ by $u^n$ and a single nonzero factor independent of $n$ chosen below. Write the resulting series as $f(\sigma;u,T)$. Each coefficient $f_n$ under conjugation of its argument by the complement has character $n$, by the pairing and the two character indices $-k,1-(n-k)$. It is unramified away from $p$ by good reduction. With all series taken modulo $T^{N+1}$,
$$
 f(\sigma\tau)=f(\sigma)+\exp(-X(\sigma)) f(\tau),\qquad
 X(\sigma)=\sum_{\substack{i\ge3\\ i\ {\rm odd}}} b_i(u)\chi_{i-1}(\sigma)T^i. \tag{39}
$$
Indeed the action on torsion uses $-\pi$ to lower the index, and the pairing moves $\sigma$ to $\sigma^{-1}$ on the torsion argument. Formula (38) then gives (39).

## The local comparison at arbitrary length

In the local field use the same representatives $V_a=\exp(\pi^{P-a})$ for all parameters, and the same roots $\alpha_a^p=V_a$. For odd $i\ge3$ let $\Psi_{i-1}$ be the scalar from [the radical correction](higher.md#removing-the-radical-dependence) for this normalized unit. Let $M_j$ be the compositum of the fields of these radicals for $i\le j$. Define
$$
 Y(u,T)=\sum_{\substack{i\ge3\\ i\ {\rm odd}}} b_i(u)\Psi_{i-1} T^i .
$$
The $Y$ here is a series and is distinct from the point classes $Y_j$. We claim that there is a series $h_u(T)$ with constant one, independent of which input $Z$ is used, such that on the subgroup fixing $M_{n-k-1}$ the cochain $f_n$ is the Kummer character of the local unit with logarithm
$$
     \pi^{P+1-n} [T^n]\left(\exp(Y(u,T)) h_u(T) Z(u,T)\right)
                         \quad\bmod \{v>P+1\}.                              \tag{40}
$$
Use integer lifts of the residue coefficients in this expression. The choices give the same power class, since $n\le N$ and the $\Psi_a$ are integral. All groups used for (40) are local decomposition groups. The exp of a log error of valuation above $P+1$ is a $p$th power.

Here are the precision details. Use the derivative series $A^*$ of [equation (18)](higher.md#local-derivatives-in-the-radical-field) through degree $N-3$, with evaluation functions over the appropriate torsion fields. The coefficient $A_j^*$ belongs to $M_j$ and has valuation at least $j-g-1$. The endpoint averaging above replaces the two-endpoint bound in that calculation. Thus the term from $\pi^b Y_{k+b}$ in the evaluation at $T_{n-k}$ has log
$$
                  \pi^{P+1-n} A^*_{n-k-1-b}\quad (0\le b<n-k).
$$
The formula uses the projected endpoints in the local group. The normalized unit obtained after removing meromorphic powers has a ratio in the domain of the exponential at these endpoints, even before projection. Indeed the nonconstant terms have at least the endpoint valuation $h_{k+b}\ge3$. This avoids any ambiguity from roots of unity in using the logarithm.

The transformation law of $A^*$ at coefficient $j$ has error of valuation at least $g-1+j$ before removing the exponential. This is the factor $\pi^{j-g-1}$ multiplying the error divisible by $p$ in the derivative of a normalized $p$th power. By (38) the exponential appearing in (18) is now
$$
 \exp\left(\sum_i b_i(u)\chi_{i-1}(\sigma)\pi^i (T/u)^i\right).
$$
The termwise projection proof of (18) applies also to products, since each monomial lowering the index by $l$ has conjugation character $l$. There are no denominator losses in the truncated exponential. In particular, after substitution of $uT$,
$$
                     B^*(T)=\exp(-Y(u,T)) A^*(uT)
$$
is invariant coefficientwise modulo valuation $g-1$. This follows from $(\sigma-1)\Psi_{i-1}\equiv\pi^i\chi_{i-1}(\sigma)\bmod\pi^P$ as in the radical correction. Initially the exponential error can multiply a term of valuation $-g-1$.

We use a trace-one element in $M_j$ of valuation at least $-(j+1)$. To verify this bound, a degree-$p$ subextension corresponds to a product of the $V_{i-1}$ with largest nonzero index $i\le j$. Its defining unit differs from one in valuation $p-i$. The $p$th root minus one has valuation $(p-i)/p$, so this subextension is totally ramified. In the integer normalization there, a uniformizer is a product of powers of this difference and of $\pi$ by Bézout. The power of the difference is prime to $p$. Under nonidentity conjugation the ratio of the differences changes from one in valuation $i$ in that normalization. Thus the uniformizer difference has valuation $i+1$ and the different exponent is $(p-1)(i+1)$.

The full extension is totally ramified since it is elementary abelian with no unramified degree-$p$ subextension. Its different exponent in the integer normalization is the sum of the different exponents of its degree-$p$ subextensions, each in its own normalization. Indeed for each hyperplane subtract the relative different exponent from the total exponent and use transitivity. In the uniformizer derivative formula the remaining sum is over automorphisms outside that hyperplane. Each nonidentity automorphism occurs in $|G|/p$ such sums, precisely the relative ramification factor in transitivity. This gives the asserted sum. Dividing by $|G|$ now bounds the normalized valuation of the different by $j+1$. The inverse different contains an element of trace one, by the trace-dual basis to an integral basis containing one. This proves the bound, including the trivial extension where we can simply take one.

Descending coefficient $j$ by this trace and then projecting to the trivial character as in (18) first gives a rational $p$-adic approximation to precision $g-2-j>0$. A priori the coefficient has valuation at least $-g-1>-P$, so the approximation is integral. Hence all coefficients of $B^*$ and $A^*$ are integral.

For the improvement in precision it is important **where each error is defined**. Write $A=A^*(uT)$ and let $E_\sigma$ be the transformation exponential for $A$. Modulo valuation $P$ we now have
$$
 \sigma B^*-B^*=\exp(-Y)\,D_\sigma,\qquad
 D_\sigma=E_\sigma^{-1}(\sigma A-E_\sigma A).
$$
The error from replacing $\exp(-\sigma Y)$ here is permitted because $A$ is integral. Coefficient $l$ of $D_\sigma$ has valuation at least $g-1+l$, since coefficient $i$ of $E_\sigma^{-1}$ has valuation at least $i$. It depends only on the restriction of $\sigma$ to $M_l$. The factor $\exp(-Y)$ outside this error is independent of $\sigma$.

Now descend coefficient $j$ of $B^*$ again with a trace-one element $\theta_j$ in the inverse different of $M_j/F$. In the difference between the approximation and the original coefficient, sum the last equation with weights $\sigma\theta_j$. For the term from coefficient $l\le j$ of $D_\sigma$, group the automorphisms by restriction to $M_l$. The weights become the conjugates of $\operatorname{Tr}_{M_j/M_l}\theta_j$, in the inverse different of $M_l/F$ by transitivity of trace against integral elements. Their valuations are at least $-(l+1)$. Hence every contribution has valuation at least $g-2$. The discarded error has valuation at least $P-(j+1)\ge g-2$ after summation. Projecting the approximation to the trivial character preserves precision because $B^*$ is invariant under the complement. This gives
$$
             A^*(uT)=\exp(Y)h^*(T)\pmod{\{v\ge g-2\}},
                     \qquad h^*\in\mathbb Z_p[T].
$$
Since $g-2>N$, multiplication by $\pi^{P+1-n}$ makes all errors harmless through index $N$.

The constant coefficient of $h^*$ is a unit by the first evaluation. The series $h_u$ of (40) is $H(uT)h^*(T)/h^*(0)$ modulo $p$. Indeed the unscaled evaluation at index $n$ convolves the coefficients of $A^*$ with the original coordinates $z'_j$ at positions $j+1$. Scaling by $u^n$ substitutes $uT$ into both series. The remaining normalization divides out $h^*(0)$ and the common scalar in the original coordinate series, including the common leading factor for the $Y_j$. These normalizations are nonzero even when the target digit is zero, since they come from fixed changes of coordinates. This proves (40).

## Kummer functionals and dependence on the quotient

For $3\le n\le N$ choose $\tau_n\in G_F$ evaluating on $F^\times/F^{\times p}$ by the local log coefficient at $P+1-n$, normalized by $\zeta$, and zero on the uniformizer and roots of unity. It fixes $M_{n-1}$, since on $V_{i-1}$ it takes the value $\mathbf1_{i=n}$. For even $n$ it fixes the $p$th roots of all real elements. We use the projected functional as in [the fourth comparison](ninth.md#the-global-comparison), taking character $1-n$ on the power classes. This can be done in one finite radical field containing the $p$th roots of all elements of the real local field. The functional extends by linear algebra on power classes and projection since its restriction already lies in that character and vanishes on the kernel of restriction. The complement on the subfields is taken compatibly. For odd $n$ extension from $F$ to $M_{n-1}$ and projection there suffice.

Write $L_n(u)=[T^n]h_u Z$. Formula (40) gives
$$
 f_n(\tau_n)=L_n+\sum_{\nu\ne0} e_{n,\nu}
         \prod_i b_i(u)^{\nu_i}\, L_{n-\sum i\nu_i}.                         \tag{41}
$$
Here $L_t=0$ below the input range. Each scalar $e_{n,\nu}$ is independent of $u$. It is the value on the class with log $\pi^{P+1-n}\prod\Psi_{i-1}^{\nu_i}/\nu_i!$, with the factorials inside the product. Thus the right hand side is triangular in the $L_t$. Using a fixed radical field even for parameter values with some $b_i(u)=0$ is legitimate because evaluation may always be restricted to a larger field of definition.

For the torsion input the left side of (41) equals $b_n(u)$, including zero in even degree. To see this, choose a $p$-division $Q$ of a character-$-2$ torsion point, also in that character for the complement. Choose the complement at the larger torsion level when needed. Pair $(\sigma-1)Q$ with $T_{n-2}$. In the action expansion (38) terms of degree $l\ge3$ multiply $\pi^l Q$ in the $p$-torsion. Only $l=n$ can contribute by the complementary characters of the pairing, or by vanishing when the index is too large. The pairing for $l=n$ is that of $\pi^3 Q$ with $T_1$, independent of $n$. At $\tau_n$ all lower action coefficients vanish. The common scalar is fixed at degree three by (40), where $L_3=d_3=b_3\ne0$. This proves the assertion.

Consequently the torsion $L_n$ are polynomials of degree at most $n-1$, by (41) and induction. Each is divisible by $J=U(1-U)$ since all $b_i$ are. As $d_3$ is a nonzero constant times $J$, triangular division by $\sum_{n\ge3} d_n T^n$ shows that the coefficients of $h_u$ through degree $N-3$ are values of polynomials $h_j(U)$ of degree at most $j$. In fact subtract the terms from lower $h_l$ at index $j+3$ and divide by $d_3$. Every term in the numerator is divisible by $J$ and has degree at most $j+2$.


## Why the scalar series is invisible to first order

For odd $i,j\ge3$ with $i+j=n$ even write $e_{i,j}$ for the coefficient in (41) multiplying $b_i L_j$. We claim
$$
                         e_{i,j}+e_{j,i}=-1 .                               \tag{42}
$$
This is a **local** assertion. Write $m=P+2-n$. Take the [norm correction](higher.md#the-equations) for $V_{i-1}$ and $V_{j-1}$, both with digit one. Its local symbol $\Sigma_{i,j}$ has boundary $V_{i-1}\wedge V_{j-1}$, cyclic value $-e_{i,j}$ at $\tau_n$ and analytic value
$$
             \mathcal R_m(\Sigma_{i,j})=(P+1-i)/m-1/2.
$$
The calculation there uses only $2(m-1)>P+1$, $v(1-V_{i-1})=P+1-i$ and the corresponding valuation for the other unit. In particular the log of the cyclic quotient through valuation $P+1$ projects to $-\pi^{m-1}\Psi_{i-1}$ in character $m-1$. For our range $g+5\le m\le P-4$, all precision bounds in [comparison (10)](ninth.md#a-comparison-on-the-real-local-field) hold. In the proof using $T=\pi^2$ the degree $m/2$ is between $3$ and $g-2$, the index $m/2+g$ is below $p$, and $m/2+2g$ is prime to $p$ and below $2p$. These are the same bounds used there. The two symbols in opposite orders have boundary sum zero. The comparison gives
$$
 -(e_{i,j}+e_{j,i})
   =-m\left((2P+2-i-j)/m-1\right)=-P=1\pmod p.
$$

Now in the torsion case (41) first gives $L_n\equiv b_n\bmod U^2$. Taking one further order gives
$$
 L_n\equiv b_n-\sum_{i+j=n} e_{i,j} b_i b_j
     \equiv b_n+\tfrac12\sum_{i+j=n} b_i b_j
     \equiv d_n\pmod{U^3}.
$$
Only odd indices at least three occur in the sums. These are identities of the polynomials constructed recursively in (41), without requiring more quotient samples. Dividing the two series as above and using that $d_3$ has a simple zero at $U=0$ gives
$$
                       h_0=1,\qquad h_l(U)\equiv0\bmod U^2
                                \quad(1\le l\le N-3).                       \tag{43}
$$
For the target at $k=4$ this proves $L_n(0)=R_n(0)$ and $L_n'(0)=R_n'(0)$. It also proves that the right hand side of (41) is polynomial of degree at most $n-2$, since $R_t$ has degree at most $t-2$.

## Interpolation of the actual global cochains

We now use the $N-1$ or more wild samples. Take the target $k=4$. For every $\sigma\in G_K$ we claim the values $f_n(\sigma;u)$ on the samples are polynomial in $u$ of degree at most $n-2$. This is an assertion about the chosen equivariant cochains, without any assumption of freeness of the Galois group.

Induct on $n$, starting with zero below index five. Consider any scalar combination of the samples killing all polynomials through degree $n-2$. Apply it to $f_n$. Formula (39) and the induction hypothesis show that the combination is a homomorphism. In fact every term of the error in additivity is a product of $b_i$'s and a lower coefficient of $f$, with degree at most $n-2$. The homomorphism is unramified outside $p$ and corresponds to a power class of character $1-n$. It is a unit class by regularity and the character at $p$. If $n$ is even the class is zero since $1-n$ is odd and different from one. If $n$ is odd it is a multiple of $V_{n-1}$. It vanishes on $\tau_n$ by (41), hence is zero as well.

This proves polynomiality by the double annihilator property of a finite-dimensional vector space. The polynomials are unique by the sample count, and (39) holds coefficientwise as a polynomial identity, by the same degree bounds. Evaluation or differentiation at zero is a fixed linear combination of the sample values, preserving continuity, equivariance and the unramified condition.

Since $X$ vanishes at $U=0$, $f_n(\sigma;0)$ is a homomorphism. By (41), (43) and the same character argument it is zero in even index and equals $R_n(0)\chi_{n-1}(\sigma)$ in odd index. Differentiating (39) at zero therefore gives in even index
$$
 f_n'(\sigma\tau)-f_n'(\sigma)-f_n'(\tau)
   =-\sum_{i+j=n}b_i'(0)R_j(0)\chi_{i-1}(\sigma)\chi_{j-1}(\tau).            \tag{44}
$$
The prime on $f_n$ denotes differentiation in the quotient parameter at zero. In particular terms of higher commutator length have disappeared. Locally (41) gives
$$
 f_n'(\tau_n)=R_n'(0)+\sum_{i+j=n} e_{i,j}b_i'(0)R_j(0).                    \tag{45}
$$

## The last comparison

For each pair in (44) choose a global symbol combination $\Xi_{i,j}$ in character $m=P+2-n$ with boundary $V_{i-1}\wedge V_{j-1}$, taking zero for equal indices. Use symbols with both arguments real $p$-units. On the subgroup fixing the $p$th roots of all real global $p$-units, (44) gives an invariant character. Its commutator is minus the alternating form associated to the displayed tensor. By [the central extension argument (11)](ninth.md#the-global-comparison),
$$
                 f_n'(\tau_n)=-\sum_{i+j=n} b_i'(0)R_j(0)r_{\tau_n}(\Xi_{i,j}).
$$
That argument works with $p$-units since the characters generating the radical extension are still odd, including the line from the valuation at $p$. Each cyclic product is still unramified away from $p$.

Finally apply [the local comparison (10)](ninth.md#a-comparison-on-the-real-local-field) to $\Sigma_{i,j}-\Xi_{i,j}$, whose boundary vanishes locally. This gives
$$
 -e_{i,j}-r_{\tau_n}(\Xi_{i,j})
 =-m\left((P+1-i)/m-1/2-\mathcal R_m(\Xi_{i,j})\right)= C(i-1,j-1).
$$
Combining this with (45) gives (37).


## A third family of global symbols

Use the two unit families of [the irregular calculation](irregular-four.md#two-families-of-symbols), and also the following family of real $p$-units, where $\eta_a=\zeta^a+\zeta^{-a}$ and $2\le a\le g$.
$$
             x=\frac{\eta_1-\eta_a}{1+\eta_1},\qquad
             y=1-x=\frac{1+\eta_a}{1+\eta_1}.
$$
Indeed $1+\eta_a$ is a unit by the quotient of the third and first cyclotomic differences at $a$. The numerator of $x$ factors as a root of unity times two cyclotomic differences and has valuation two. This family is useful, for example, at $p=193,n=48$, where the old exterior matrix has rank 46 on 47 columns and cannot reach the pair with indices $2,44$ in negative-character notation.

Use local coordinates consisting of $v/2$ and all positive even log coefficients through $P-2$. On global real $p$-units their reduction is an isomorphism by regularity, the $g-1$ unit generators above and the valuation of $2-\eta_1$. Accordingly the exterior matrix in weight $m$ has one extra column pairing the valuation with weight $m$. Choose combinations giving exactly the required unit pair and zero in that extra column.

For the third family use $T=\pi^2$ in [the regulator formula (13)](ninth.md). Compute the two formal logs from $x/T$ and $y$, with $L_i,M_i$ in the notation there, and add
$$
                            M_t(1/t-1/j),\qquad j=m/2,\quad t=g+j,
$$
to (13). Indeed $d\log x$ has an extra $dT/T$ term. In the power series for $\operatorname{Li}_2(x)$ this contributes $-M_l/l$ at positive index $l$. The logarithm of $T$ itself is zero on evaluation. In the comparison form $W_m$ the additional term is $-l_m(y)/j$. The contributions at $l=j$ cancel. The correction at $t$ acquires the factor $-p$ before division by $p$, giving the term displayed. At $j+2g$ the index is prime to $p$ so this extra contribution has no denominator loss. For larger indices the same valuation estimates as for (13) apply. The program compares the rank before and after appending the regulator column.

## Two finite tests of the proposal

Run `python derivative.py` and `python geometric.py` with python-flint and assertions enabled. The [first program](derivative.py) checks the action from the truncated Jacobi sum at a split prime, then compares the standard-pair and full-line controls for (37). It uses the [full bivariate formula](primitive.py). The [second program](geometric.py) differentiates (31) directly, retaining only the constant and linear terms at zero. It uses a single squarefree polynomial $h$ of all distinct nonstandard residues. In particular its rank test does not need the factorization types of these residues. It obtains $h$ from the existing block routine and checks the factorization with multiplicities.

For this latter test suppose every nonstandard geometric permutation orbit has size six, which the program verifies by excluding the fixed points. Write $d=\deg(h)/6$. Symmetrize the weight function by summing over the six substitutions and reduce it modulo $h$. The coefficient rank of these polynomials equals the rank of the equations on the $d$ geometric orbits. Indeed extension of scalars to a splitting field preserves rank and evaluation at all the roots is invertible on polynomials of degree below $\deg(h)$. Repeating the value on every root of a given orbit does not change rank. This works over the splitting field before imposing Frobenius symmetry.

For every regular prime from 47 through 229 inclusive, the program gets rank $d-1$ using all even indices $8\le n\le g-3$. At 71 the first $d-1$ rows alone have rank only $d-2$. The program checks that the line multiplicities lie in the kernel by the reciprocal logarithmic derivative trace. There is at least one simple orbit and all multiplicities are one or two. Hence for an orbit of degree below the proposed minimum the only possible solution is empty. In fact the scalar in the kernel is the actual multiplicity at a simple orbit, less than $p/6$. Multiplying it by one or two produces no wrap modulo $p$. A positive scalar would therefore give at least the whole residual degree. This test concerns the nonstandard part only.

[Derivative.lean](Derivative.lean) checks the annihilator step assuming character detection, the first-order product cancellations, the endpoint and two trace precision bounds, and lifting the scalar multiple to integers. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Derivative.lean` from `notes/uniform-fermat/lean`. It does not formalize the arithmetic hypotheses, the regulator calculations or the rank test. Proving (37) has sufficient rank in general and handling exceptional characters at arbitrary irregular primes remain open.
