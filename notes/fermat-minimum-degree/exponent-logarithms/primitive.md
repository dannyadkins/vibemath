# Polynomial weights of the specialization orbits

**Research draft.** At the exponent prime the weighted logarithm tests can be written in terms of polynomials of bounded degree in the quotient parameter, independent of the size of the field. The key is a cancellation at the apparent pole $u=x^p$. We give an identity through index $p-2$, then explain which low coefficients enter the [descent](six.md). The polynomial identities are in characteristic $p$. The application to global points depends on the earlier arithmetic arguments, which need independent review.

## The polynomial primitive

Keep the notation $p\ge11$, $u=1/(1+r)$, $a=i$, $b=[ri]$, $q=a+b$ of [the binomial equations](bernoulli.md). Write $U$ for an indeterminate. Set
$$
 \ell(x)=\sum_{j=1}^{p-1}x^j/j,\qquad
 F_1(x,U)=\ell(x),\qquad
 \frac{\partial F_{n+1}}{\partial x}=\frac{U-x}{x(1-x)}F_n,\qquad
 F_{n+1}(0,U)=0 .                                                          \tag{31}
$$
Take the primitive of degree below $p$ in $x$. Through $n=p-2$ this defines polynomials of degree at most $n-1$ in $U$, vanishing at both $x=0,1$. Indeed by induction the integrand is polynomial of degree at most $p-2$ in $x$. For every $u\in\mathbb F_p\setminus\{0,1\}$ the specialization is
$$
 F_n(x,u)=\sum_{i\in I_r}q^{-n}\binom qa x^a(1-x)^b ,
$$
by [equation (23)](poles.md#the-five-sets-of-columns). Thus the vanishing at one holds at all $p-2$ arguments and hence identically in $U$.

Suppose the quotient is wild. In [the analytic disk through the cusps](fourth.md#an-analytic-disk-through-the-three-cusps), with parameter denoted here by $x$ instead of $s$, the pullback of $\eta_i$ reduces to
$$
 x^a(1-x)^b \frac{u-x}{u-x^p}\frac{dx}{x(1-x)} .
$$
This follows by logarithmic differentiation of $v=x(1-x)^r$ and use of $t\equiv x^p$. Thus the **actual integrated** $W_{1-n}$ at a point of reduction $x$ is
$$
                              \frac{F_n(x,u)}{u-x^p}.                         \tag{32}
$$
To check the constant and all possible Frobenius powers, use $X=1/(1-x/u)$. The right hand side of (32) is a polynomial of degree at most $p$ in $X$, since $u-x^p=u/X^p$. It vanishes at the three cusp arguments $X=0,1,-1/r$. By the [precision estimate on the disk](fourth.md#integrating-modulo-the-exponent), the integral modulo $p$ is a polynomial of degree at most $2p$ in $X$, with the same derivative and the same three zeros. Their difference is a polynomial of degree at most two in $X^p$, hence zero. Formula (32) also applies for $n=1$ by (23).

## A diagonal identity

Use a separate variable $T$, truncating modulo $T^{p-1}$. Define
$$
 b_j(U)=\frac{B_{p-j}}{j^2}\left(U^j+(1-U)^j-1\right)
       \quad(3\le j\le p-2,\ j\ {\rm odd}),\qquad
 \sum_{n\ge0} d_n(U)T^n = \exp\left(\sum_j b_j(U)T^j\right).
$$
Here $B_k$ is the Bernoulli number. We have the identity of polynomials in $x$
$$
       1-\sum_{n=1}^{p-2} F_n(x,x^p)T^n
          = \exp(-\ell(x)T)\sum_{n\ge0}d_n(x^p)T^n .                        \tag{33}
$$

Write $A$ for the left side. Since $\ell'(x)=(x-x^p)/(x(1-x))$, (31) gives $\partial_x A=-T\ell'(x)A$. Thus the logarithm of $A$ has linear term $-\ell(x)T$ and all higher coefficients are polynomials in $x^p$. In degree $n$ they have $x$-degree strictly below $np$ by the degree bounds for $F_n$. To determine each coefficient it suffices to evaluate at $x=u\in\mathbb F_p\setminus\{0,1\}$.

Use the Lagrange weights $\lambda_i$ of [equation (20)](poles.md#a-binomial-identity). At $x=u$ we have
$$
 A(u,T)=\sum_{i\in I_r}\frac{\lambda_i}{1-uT/i}=\frac{1}{H(uT)}\pmod{T^{p-1}},
 \qquad H(Z)=\prod_{i\in I_r}(1-Z/i).
$$
The second equality is the partial fraction expansion, including $\sum\lambda_i=1$. In degree $j$ the logarithm on the right has coefficient $u^j\sum_{i\in I_r} i^{-j}/j$. It vanishes for even $j$ by the partition into opposite halves. For odd $j\ge3$ the [floor-sum calculation (28)](bernoulli.md#local-interpolation), now with $m=p-j$, gives
$$
 \sum_{i\in I_r} i^{-j}=\frac{B_{p-j}}{j}\left(1+r^j+(-1-r)^j\right).
$$
Indeed $m$ is even with $2\le m\le p-3$ and the same Faulhaber argument is valid, including $m=2$ for odd $p$. Multiplying by $u^j/j$ gives $b_j(u)$ as desired. This proves (33) for all primes in range, including irregular ones.

## Removal of the poles

For the rest assume $B_{p-3}\ne0\bmod p$. Thus $d_3=-B_{p-3}U(1-U)/3$ is nonzero. Set $c_1=c_2=0$ and $c_n=d_n/d_3$ for $n\ge3$. Each quotient is polynomial of degree at most $n-3$, since the $b_j$ vanish at zero and one and have degree at most $j-1$.

Let $O$ be any orbit of noncuspidal roots of $\ell$ under Frobenius and the permutations $x\mapsto1-x,1/x$, counted without repetitions. This includes the sixth-root pair $G$. Put
$$
 P_n(O;U)=\sum_{x\in O}\frac{F_n(x,U)}{U-x^p},\qquad
 R_n(O;U)=P_n(O;U)-c_n(U)P_3(O;U).                                         \tag{34}
$$
Equation (33) gives $F_n(x,x^p)=-d_n(x^p)$ at each such $x$. Every individual summand of the difference has zero numerator at its pole. Consequently $R_n$ is polynomial over $\mathbb F_p$ of degree at most $n-2$ (zero for $n=1$). This does not require $\ell$ to be squarefree.

The removal is exactly the one used in the [local direction calculation](bernoulli.md#the-local-direction) through degrees $n<g$. Indeed (29) gives $F_D/H=c(\exp(-QT)/H(T)-1)$ modulo $T^g$. Replacing $T$ by $uT$ and using $[T]\log H=-Q$ gives $c(\sum d_n(u)T^n-1)$ in this range. Hence the ratio of $W_{1-n}$ to $W_{-2}$ on that direction equals $c_n(u)$, by (27). In using the arithmetic statement we require the corresponding hypotheses on the quotients. The algebraic identities themselves hold without them.

## Permutation symmetry

Put $S=1-U+U^2$, $J=U(1-U)$ and $\Delta=(2U-1)(U+1)(U-2)$. Then
$$
              R_n\in \Delta\cdot
              \operatorname{span}\{ S^a J^b : 2a+3b=n-5,\ a,b\ge0\}.          \tag{35}
$$
First, the change $x\mapsto1-x,\ U\mapsto1-U$ fixes $F_n$. Inversion gives
$$
 F_n(1/x,1/U)=(-1)^n U^{1-n}x^{-p} F_n(x,U).
$$
To see this at $u$ put $c=p-a-b$. The exponents become $(c,b,a)$, $q$ becomes $-u q$ and the new binomial is $\binom{p-a}b=(-1)^b u\binom qa$. The sign cancels the one from $(1-1/x)^b$. After clearing the powers of $U$ both identities follow by interpolation in degree at most $n-1$. It follows that $P_n(1-U)=-P_n(U)$ and $P_n(1/U)=(-1)^{n+1}U^{2-n}P_n(U)$. The $b_j$ are symmetric and transform by $(-U)^{-j}$ on inversion. Thus $R_n$ has the same covariance as $P_n$.

Homogenize to degree $n-2$ in the triple $(U,1-U,-1)$ with sum zero. The two transformations are exactly the alternating action of the swaps of the first two and of the first and last entries. An alternating polynomial on this plane is divisible by the three pair differences, whose product agrees with $\Delta$ up to sign. The quotient is symmetric and is generated by the elementary symmetric functions of degrees two and three. For example lift the quotient to a homogeneous polynomial in three variables and average over all six permutations before restricting back to the plane. This gives (35). In particular $R_2,R_4,R_6$ vanish, while $R_5,R_7,R_8,R_9,R_{10}$ belong to the single lines generated by $\Delta,\Delta S,\Delta J,\Delta S^2,\Delta SJ$ respectively. At $n=11$ the space can have dimension two, and the first **even** index for which this is possible is $n=14$.


## The standard pair in closed form

For the sixth-root pair $G$ we get
$$
             P_3(G;U)=-\frac{B_{p-3}}9\,\frac{\Delta}{S},
             \qquad R_5(G;U)=-\frac{7B_{p-5}}{270}\,\Delta.                 \tag{36}
$$
Indeed $S P_3(G)$ is polynomial of degree at most three and alternating in that degree, so both numerators are determined by their values at zero. Write $L_j(x)=\sum_{a=1}^{p-1} x^a/a^j$. By (31), $F_j(x,0)=L_j(1-x)$, since the derivatives and values at $x=0$ agree inductively. For odd $j=3,5$ set $T_j=\sum_{x\in G} L_j(x)$. The relation $L_j(x)=-x^p L_j(1/x)$ follows by reversing the sum. Since $1/x=1-x$ on $G$, we get $P_j(G;0)=-2T_j$.

To compute $T_j$ the sum of the $a$th powers of the two roots is
$$
          1-2\mathbf1_{2\mid a}-3\mathbf1_{3\mid a}+6\mathbf1_{6\mid a}.
$$
For $m=p-j$ and $d=2,3,6$ the contribution from indices divisible by $d$ before these multipliers is
$$
 d^{-j}\sum_{i=1}^{\lfloor(p-1)/d\rfloor}i^{m-1}
 = d^{-j}\frac{B_m(1/d)-B_m}{m}\pmod p .
$$
Here $B_m(X)$ is the Bernoulli polynomial. The upper endpoint plus one reduces to $1/d$ or $1-1/d$, and $m$ is even. The distribution formula for Bernoulli polynomials gives $B_m(1/d)$ as $B_m$ times, respectively,
$$
 2^{1-m}-1,\qquad (3^{1-m}-1)/2,\qquad
 (2^{1-m}-1)(3^{1-m}-1)/2.
$$
For instance sum $B_m(i/d)$ over residues using its exponential generating function, then remove the nonprimitive residues and use reflection. Substitution gives $T_3=B_{p-3}/9$ and $T_5=5 B_{p-5}/54$. Finally $c_5(0)=3B_{p-5}/(5B_{p-3})$ by taking the linear coefficients of $b_5$ and $b_3$. This gives (36), since $\Delta(0)=2$.

Thus for regular $p\ge31$ at every wild quotient with $\Delta(u)\ne0$ the two normalizations in [the six equations](six.md) are nonzero. Indeed $S(u)=0$ is impossible at a wild quotient. At $37$ the second reference degenerates identically because $37$ divides the numerator of $B_{32}$.

## A single scalar for the sixth equation

Suppose $B_{p-3}B_{p-5}\ne0$ in the residue field. Write $R_5(O)=a_O\Delta$ and $R_8(O)=b_O\Delta J$. On removing both references the index-eight coefficient becomes
$$
           \left(b_O-a_O b_G/a_G\right)\Delta J .
$$
By (27), after the first seven coefficients vanish, this is the weight from [the sixth equation](residue-test.md) up to a common nonzero scalar on each usable quotient. More precisely, the program there divides the original logarithm by $(1+r)/r=1/(1-u)$, so its weight is $-(1-u)u^{-7}$ times this expression at $U=u$. Hence changing the wild quotient alone can never strengthen this particular test. The proof of the sixth equation itself still requires its global hypotheses.

## Reproduction

Run `python primitive.py` in this directory with python-flint. The [program](primitive.py) verifies (33) by coefficient comparison, divides out the poles in each finite quotient ring, tests both symmetries, checks (36) and compares the result with the original integration routine. Its fourteen examples include $37$, where the standard-pair comparison must stop before the division by $a_G$. It performs the direct primitive comparison even in these degenerate cases.

The comparison ran on 432 parameters, with 372 comparisons of the sixth weights after the nonvanishing conditions. Run `python primitive_rank.py` to compare the [eighth-kernel matrices](higher.md) at $r=2,3,4$ for $p=311,331,641,997$. In each example, stacking the first $j=1,2,3,4$ weight rows has rank profile $(1,2,3,4)$ for $r=2$ alone and $(1,2,3,5)$ for either of the two larger parameter sets. This confirms a gain in rank at the fourth weight, which concerns index fourteen.

[Primitive.lean](Primitive.lean) checks uniqueness from the three cusp values, pole cancellation and its degree saving given the diagonal identity, the two dimension counts, and the scalar calculations for the pair and index-eight residual. Run `lake env lean ../../fermat-minimum-degree/exponent-logarithms/Primitive.lean` in `notes/uniform-fermat/lean`. The derivations of the diagonal identity and the symmetry are manuscript arguments.
