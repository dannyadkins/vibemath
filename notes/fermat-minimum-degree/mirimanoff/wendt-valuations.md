# Exact growth of a Wendt valuation on adjoining prime-power roots

For $n\ge1$ put
$$
 W_n^*=\left|\prod_{\zeta,\eta\in\mu_n,\;1+\zeta\ne\eta}(1+\zeta-\eta)\right|.
$$
The conjugates permute the nonzero factors, so this is a positive rational integer. For $6\nmid n$ it is the absolute value of Wendt's determinant. When $6\mid n$, it retains the contributions away from the two exact torsion solutions. [Helou and Terjanian on the ordinary determinant](https://www.sciencedirect.com/science/article/pii/S0022314X04002008)

**Valuation formula.** Write $n=mq^a$, $q$ prime, $q\nmid m$. Let $N$ be the number of $t\in\overline{\mathbb F}_q$ such that $t^m=(1+t)^m=1$; let $N_1$ count those in $\mathbb F_q$. For $a\ge1$ when $q\ge5$, and for $a\ge2$ when $q=2,3$, we have
$$
 v_q(W_{mq^a}^*)-v_q(W_{mq^{a-1}}^*)
           = q^{a-1}\big((q+1)N+N_1\big).                              \tag{1}
$$
The counts are finite-field gcd degrees, irrespective of the splitting field of $X^m-1$.

Fix an embedding at $q$, using $v(q)=1$. Reduction identifies the prime-to-$q$ roots of unity of order dividing $m$ with $\mu_m(\overline{\mathbb F}_q)$. For each pair $\xi,\chi\in\mu_m$ with $1+\bar\xi=\bar\chi$, adjoin the twists $\zeta=\xi\omega^i,\eta=\chi\omega^j$, with $\omega$ primitive of order $q^a$ and at least one of $i,j$ a unit modulo $q$. All other residue pairs have valuation zero. The uniformizer $T=\omega-1$ has $v(T)=1/e$ for $e=q^{a-1}(q-1)$. Expand
$$
             1+\xi(1+T)^i-\chi(1+T)^j .
$$
The constant term is in $q$ times the unramified integers. If $\bar\xi i\ne\bar\chi j$, the linear term gives valuation $1/e$, since $e>1$ throughout the claimed range. When $q=2$ the linear term cannot vanish: with both digits odd its residue is $\bar\xi-\bar\chi=-1$. For odd $q$, if it vanishes then both digits are nonzero and $\bar\xi/\bar\chi=j/i$ lies in $\mathbb F_q$. As the two residues differ by one, they are themselves in $\mathbb F_q$. In this case the quadratic coefficient is a unit. Otherwise the two equalities $\bar\xi i=\bar\chi j$ and $\bar\xi i(i-1)=\bar\chi j(j-1)$ would force $i=j$ and then $\bar\xi=\bar\chi$. Here $e>2$ for odd $q$, so the valuation is exactly $2/e$. These computations also preclude any new exact zero on the indicated levels. [Lean proof of the two-coefficient cancellation test](ResultantBudget.lean)

For each of the $N$ pairs there are $q^{2a}-q^{2a-2}$ new twists. For each rational pair there are $(q-1)q^{2a-2}$ twists with vanishing first digit. At two there are no rational pairs. Dividing these counts by $e$ gives (1).

## Uniform estimates for the initial level

Set $a_0=0$ for $q\ge5$, and $a_0=\min(a,1)$ at two and three. Put $n_0=m q^{a_0}$. Then
$$
  v_q(W_n^*)\log q\le 13n\log q+9q n_0\log 3 .                          \tag{2}
$$
Indeed, summing (1) beyond $a_0$ costs at most $4n$ in valuation using $N_1\le N\le m$. On the initial level fix two twists $\rho,\sigma\in\mu_{q^{a_0}}$, at most nine choices in total for the pair. Only $m$ values of $\xi\in\mu_m$ can contribute at all, with $\chi\in\mu_m$ uniquely specified by the residue condition. At most $q$ values of $\xi$ per twist can have $v(1+\rho\xi-\sigma\chi)>1$.

For this last assertion take the unramified Frobenius extended to fix the totally ramified $q$-power roots. Closeness to order greater than one implies the same for $1+\rho\xi^q-\sigma\chi^q$. Raising the original congruence to the $q$-th power gives $v(F(\xi))>1$, where
$$
            F(X)=1+\rho X^q-\sigma^{1-q}(1+\rho X)^q .
$$
The linear coefficient has valuation one. Divide $F$ by a coefficient of least valuation to get a nonzero reduction of degree at most $q$. It vanishes at $\bar\xi$; the distinct choices have distinct residues. For each exceptional nonzero value use its algebraic norm from $\mathbb Q(\mu_{n_0})$: all archimedean moduli are at most three, so $v(1+\rho\xi-\sigma\chi)\log q\le n_0\log3$. This proves (2) including at $q=2,3$. Exact zeros are discarded before taking norms.

If $q\mid n$ and $q\ge5$, then $n_0=m\le n/q$. Consequently all primes dividing $n$ combined contribute $O(n\log(2n))$ to $\log W_n^*$, with an absolute implied constant. At primes $q\le Y$, (2) and the Chebyshev estimate give total contribution $O(nY^2/\log(2Y))$. For each **fixed** prime one can also deduce $v_q(W_n^*)=O_q(n)$ directly from (2).

The [exact check](wendt_valuations.py) compares 469 increments through $n=320$ with independently computed integer resultants. It also verifies the required divisibility by the residual Fermat discriminant for the 37 primes from 11 through 179. For primes through 83 it checks the derivative estimate for the full residual polynomial using Arb intervals for all complex roots. For primes through 43 it checks coprimality against 80 short multiplicative relations at each exponent. The [application to rational factors of the Fermat line section](factor-resultant.md) combines these estimates with an archimedean lower bound.

## A shorter relation at a prime away from the order

There is a second uniform bound
$$
                 v_q(W_n^*)\log q\ll n\log q+q^2\sqrt n.                 \tag{3}
$$
For $q=2,3$ use (2). For $q\ge5$, the initial level in (1) has order $m$ prime to $q$, so the only twists in the preceding initial-level proof are $\rho=\sigma=1$. There are at most $q$ exceptional pairs. For each with finite $v=v_q(1+\xi-\chi)>1$ we claim
$$
                          (v-1)\log q\ll q\sqrt m.
$$

Take $L=\lceil\sqrt m\rceil$. The $(L+1)^2$ products $\xi^i\chi^j$, $0\le i,j\le L$, lie in $\mu_m$. Thus $\xi^a\chi^b=1$ for a nonzero integer pair with $|a|,|b|\le L$. Define $a_+=\max(a,0)$, $a_-=\max(-a,0)$, and similarly for $b$. Put
$$
       A(X)=X^{a_+}(1+X)^{b_+}-X^{a_-}(1+X)^{b_-}.
$$
It has degree at most $2L$, coefficient one-norm at most $2^{L+1}$, and $v_q(A(\xi))\ge v$ by substitution. This also covers negative $a,b$ since all denominators are units at the original pair.

Put $F_q(X)=((1+X)^q-1-X^q)/q$. Frobenius at the unramified prime takes $\xi,\chi$ to their $q$-th powers and preserves valuation. Subtracting the two congruences gives $v_q(F_q(\xi))\ge v-1$. In $F_q$ remove $X,X+1,(X^2+X+1)^{b_q}$, where $b_q=1,2$ in the usual residue classes. All removed factors are units at $\xi$. For the last one, if $\bar\xi$ is a primitive cube root, uniqueness of prime-to-$q$ lifts gives a primitive cube root $\xi$ and $\chi=1+\xi$ exactly, excluded from the product. The remaining polynomial is $R_q(-X)$ up to sign and hence has valuation at least $v-1$ at $\xi$.

This polynomial and $A$ are coprime over $\mathbb Q$. Otherwise a residual root $x$ of the exponent-$q$ Fermat section would give a relation between $x$ and $1-x$ up to sign. All six transforms of $x$ occur among its Galois conjugates by the factor correspondence. At a vertical conjugate both moduli equal $r>1$, forcing $a+b=0$. At a conjugate with moduli $1/r,1$, the same relation forces $a=0$. For $q=5,7$ the residual polynomial is constant and coprimality is immediate.

The nonzero integer resultant of these polynomials belongs to their integral ideal. Its log modulus is $O(qL)$: the coefficient one-norm of $R_q(-X)$ is at most $\exp(O(q))$ since it is a monic factor of $F_q$, by the coefficient–Mahler bound and $\|F_q\|_1\le 2^q$. Apply Hadamard to the Sylvester matrix using these one-norms. Evaluating the integral Bézout identity at $\xi$ gives the claim. Summing over the exceptional pairs and adding the ordinary residues and the increments in (1) proves (3). It uses the sixfold factor symmetry at the auxiliary exponent $q$, for which full Mirimanoff irreducibility is unnecessary.
