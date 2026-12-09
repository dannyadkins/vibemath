# A power decomposition for the rational sextic equation

Let $N_j(B,C)$ be the power sum of the three roots of $T^3-T^2+BT-C$. For an odd prime $p=2m+1\ge5$, suppose $N_p(B,C)=0$ with $B=b/d,C=c/d$, $d>0$ and $\gcd(d,b,c)=1$. These are ordinary common-denominator coordinates. At exponent 29 they parametrize the noncentral rational points on the permutation quotient. Under the [odd class-number hypothesis](README.md), any non-torsion sextic would give one of these points.

**Descent.** There are coprime positive integers $u,v$, with $uv=d$, and a sign $\sigma$, such that
$$
 b-c=\sigma\,u^m/p^\epsilon,\qquad
 L_p(d,b,c)=\sigma\,v^m/p^{1-\epsilon},\qquad \epsilon={\bf1}_{p\mid u}.
$$
Here $L_p$ is an explicitly computable primitive homogeneous integer form of degree $m-1$. The primes dividing $u$ are exactly the denominator primes dividing $b-c$. Every prime dividing $v$ divides $b$ and does not divide $c$. This gives a denominator-only search: for fixed $d$ enumerate its unitary divisors $u$, choose the sign, determine $b-c$, and solve a single monic-up-to-sign polynomial of degree $m-1$ in $b$ for each choice. It covers arbitrarily large numerators.

To prove this, write $F_p=d^m N_p(b/d,c/d)$. Newton's recurrence, or the generating function $-\log(1-T+BT^2-CT^3)$, gives monomials $B^i C^j$ with $2i+3j\le p$. Thus $F_p$ is homogeneous integral of degree $m$. Frobenius on the elementary symmetric polynomials gives $N_p(B,C)\equiv1\pmod p$. For example one may first use three independent roots in characteristic $p$, then set their first elementary symmetric function to one in the symmetric polynomial ring. At $C=B$ the coordinate cubic is $(T-1)(T^2+B)$ and its odd power sum is one. Division by the monic linear factor $C-B$ gives an integral polynomial $L_p$ satisfying
$$
 F_p=d^m+p(c-b)L_p(d,b,c),\qquad L_p(0,b,c)=(-b)^{m-1}.
$$
For the second identity the highest ordinary degree $m$ in $N_p$ can have only $B^m$ and $B^{m-1}C$. Their coefficients are opposite since $N_p(B,B)=1$. The coefficient of $B^{m-1}C$ is $p(-1)^{m-1}$ by the logarithmic generating function, using one $CT^3$ and $m-1$ copies of $-BT^2$.

Now $p(b-c)L_p=d^m$. A prime dividing both $b-c$ and $L_p$ would divide $d$ and hence divide $b$ by the second identity, contradicting primitivity. Thus $b-c,L_p$ are coprime and have the same sign. Every prime dividing $d$ occurs in one of them, including $p$, since $m\ge2$ and its valuation on the right is a multiple of $m$. Group $p$ with its divisible factor; each of the two resulting coprime positive factors is an $m$th power. For $q\mid v$, reduction of $L_p$ modulo $q$ forces $q\mid b$. [Lean coprime-power extraction](SexticPowerDescent.lean) · [Symbolic certificates](check_sextic_powers.gp)

The [modular denominator calculation](integral-modular-fibers.md#an-exact-denominator-formula-at-rational-unordered-points) uses the same two coprime factors to recover the exact leading coefficient of the ordered ratio polynomial.

## A denominator gap at 29

In the cube-root disk at 29, every such rational point has $d>10^{388}$. Moreover the product of the full denominator prime powers **outside** the cube-root reductions is greater than $10^{57}$. This is a manuscript consequence of the prior [cuspidal descent and its finite certificates](cuspidal-descent.md). It applies to the quotient itself. The result is separate from the existing projective-height lower bound.

Put $\delta=b-c$ and $L=L_{29}(d,b,b-\delta)$. As a polynomial in $b$, it has leading term $-b^{13}$. For $1\le j\le13$, the coefficient of $b^{13-j}$ is homogeneous of degree $j$ in $d,\delta$ and has $\delta$-degree at most $2j/3$. Indeed a monomial $B^i\delta_0^h$ in $(N_{29}(B,B-\delta_0)-1)/\delta_0$ requires an original $B^r C^s$ with $r+s=i+h+1$ and $s\ge h+1$. Thus $2i+3h\le26$. Homogenization gives the asserted restriction. The coefficient sums of absolute values, in increasing order of $j$, are
$$
 1,13,45,141,427,1043,2269,4201,6567,8410,8388,5896,2248.
$$
Each, even after adding one, is at most $4^j$. The certificate checks these integers exactly. Set
$$
 T=\max\{d,(d|\delta|^2)^{1/3},v^{14/13}\}.
$$
Then $d^{j-h}|\delta|^h\le T^j$ for $3h\le2j$. The descent bounds $|L|\le v^{14}$. Subtract its fixed value in the polynomial in $b$, changing only the constant term. The coefficients after the leading term are bounded by $(4T)^j$. The geometric series root bound gives $|b|<8T$.

Let $W$ be the product of the full powers of denominator primes at which the quotient point has cube-root reduction. The previous local calculation gives $W^2\mid b-5d$ and $b\ne5d$ in the 29-adic cube-root disk. Each such prime divides $v$: the cube-root chart has $C$ of negative valuation and $B$ integral, so $q\mid b$ and $q\nmid c$. The known isolating primes have product $Q\mid W$, with $Q^{14}/58>10^{4641}$. In particular $W$ is larger than $10^{331}$. From $|b-5d|\le13T$, $|\delta|\le u^{14}$ and $u=d/v\le d/W$, one of the following must hold:
$$
 d\ge W^2/13,\qquad
 d\ge W^{34/29}/13^{3/29},\qquad
 d\ge (W^2/13)^{13/14}.
$$
For the middle term use $d|\delta|^2\le d^{29}/W^{28}$. At this size of $W$ the middle bound is smallest. Thus $d/W\ge W^{5/29}/13^{3/29}>10^{57}$ and $d>10^{388}$. These last comparisons use the stronger stated value of $Q$; equivalently $Q^5>10^{57\cdot29}13^3$ and $Q^{34}>10^{388\cdot29}13^3$. In particular some denominator prime outside the cube-root reductions is necessary. No class-number hypothesis enters this implication for rational quotient points. The rational points and $D(29)$ still require a global exclusion.
