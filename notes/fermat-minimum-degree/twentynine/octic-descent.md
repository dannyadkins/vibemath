# A two-prime descent for the octic equation at exponent 29

Let $L_0=2$, $L_1=1$, $L_j=L_{j-1}-U L_{j-2}$. Suppose $u$ has degree eight over $\mathbb Q$ and $L_{29}(u)$ is a nonzero 29th power in $M=\mathbb Q(u)$. Let $h=\sum_{i=0}^8 a_iU^i$ be its primitive integral minimal polynomial with $a_8>0$, and $H=\max|a_i|$.

**Computer-assisted theorem, proof draft.** The projective zeros of $h$ at 29 and 59 are supported on $0,1,\infty$, with the same three multiplicities at both primes. Moreover $H>3^{29}=68{,}630{,}377{,}364{,}883$. These assertions about the octic equation are unconditional. The [reduction of a degree-16 Fermat point to this equation](closed-disks.md#an-equivalent-octic-equation) uses the odd class-number hypothesis for $\mathbb Q(2^{1/29})$. The unrestricted existence of such a point remains open.

The same height bound applies to every $u\ne0,1$ of degree $d\le8$ with $L_{29}(u)\in\mathbb Q(u)^{\times29}$. Pad its minimal polynomial by $U^{8-d}$ throughout the proof. The added zeros satisfy $L_{29}(0)=1$, leave the coefficient height unchanged, and contribute unit factors to the norm below. The final list of padded polynomials then forces $u=0$ or $1$ throughout the bounded range.

## One field for all octics

Let $\xi=\zeta_{29}$, $K=\mathbb Q(\xi+\xi^{-1})$, $s_j=2-\xi^j-\xi^{-j}$, and $s=s_1$. The fourteen conjugates $s_j$ for $1\le j\le14$ each generate the unique prime $\mathfrak p$ over 29. Indeed $s_j=(1-\xi^j)(1-\xi^{-j})$ and its absolute norm in $K$ is 29. Their pairwise differences are units away from 29 by the factorization of $z+z^{-1}-w-w^{-1}$. The roots of $L_{29}(U)$ are $1/s_j$. To see this, take $U=z(1-z)$ and $z/(1-z)=-\xi^j$. The constant coefficient determines the factorization
$$
L_{29}(U)=\prod_{j=1}^{14}(1-s_jU).
$$

Set $S=s^8h(1/s)$. Away from 29 its ideal valuations in $K$ are multiples of 29. For a place $w$ of $M$ over $q\ne29$ where $u$ has a pole, $v_w(L_{29}(u))=14v_w(u)$ and hence $29\mid v_w(u)$. The Gauss norm of the primitive polynomial gives
$$
v_q(a_8)=\sum_{w\mid q} f_w\max(0,-v_w(u)).
$$
In each factor field of the étale algebra $M\otimes K$, at a pole of $u$ the valuation of $1-su$ is a multiple of 29. At an integral place at most one of the fourteen factors can vanish in the residue field, so each valuation is again a multiple of 29. Taking the norm of $1-su$ over the full algebra gives $S/a_8$. This argument allows $M$ and $K$ to intersect.

Let $m$ be the number of embeddings of $M$ into $\overline{\mathbb Q}_{29}$ at which $u$ has a pole. Count all embeddings, including those above a ramified place. Write $v(29)=1$ on the algebraic closure. At a pole with local ramification index $e\le8$, the local 29th-power condition gives $e+14e v(u)\equiv0\pmod {29}$. Consequently $-v(u)\ge29/e-2\ge13/8$. In the product expression for $S$, the valuation at $\mathfrak p$, normalized by $v_{\mathfrak p}(s)=1$, is therefore
$$
14v_{29}(a_8)+\sum_{\text{pole embeddings }\sigma}(1+14v(u^\sigma))=m.
$$
Writing $\nu=v_{29}(a_8)$, we also have $\nu\equiv-2m\pmod {29}$ by the Gauss formula at 29. Thus $a_8=29^\nu A^{29}$ for a positive integer $A$ prime to 29.

The ideal of $S/s^m$ is a 29th power of an integral ideal prime to $\mathfrak p$. The class number of $K$ equals one. PARI/GP certifies this unconditionally with the following commands.

~~~gp
b=bnfinit(polsubcyclo(29,14));
[b.no,bnfcertify(b)]
~~~

Both outputs in the pair are one. This computation concerns the real cyclotomic field, a different field from the one used in the degree-16 reduction.

## Recovering the global unit class at 29

The quotient $\mathcal O_K/(29)$ is $\mathbb F_{29}[s]/s^{14}$, since $\mathcal O_K=\mathbb Z[s]$ and $s$ generates $\mathfrak p$. On units reduce to this ring, divide by the constant coefficient, and apply the logarithm truncated after degree thirteen. This is additive on products by the formal logarithm identity through degree thirteen. Its target is the thirteen-dimensional space spanned by $s,\ldots,s^{13}$. It kills 29th powers of local units.

For $i=2,\ldots,14$ the units $s_i/s$ have logarithm rows with determinant $27\bmod29$ in this order. The [local certificate](octic_descent.py) computes the rows by the recurrence for $\xi^i+\xi^{-i}$. Dirichlet's unit theorem gives global unit rank thirteen, and both signs are 29th powers. These rows therefore identify the global unit group modulo 29th powers with the logarithm space. In particular the local logarithm of $S/s^m$ uniquely specifies its global unit factor modulo 29th powers.

For $k<m$, $29^2\mid a_{8-k}$. In each term of the corresponding elementary symmetric sum multiplied by $a_8$, at least $m-k$ pole embeddings have been omitted. Each omitted pole contributes at least $13/8$ to the valuation after canceling the total pole order against $v_{29}(a_8)$. Thus $S/s^m$ modulo $(29)$ is given by $a_{8-m}+a_{7-m}s+\cdots+a_0s^{8-m}$. The constant $a_{8-m}$ is a unit, since the term selecting every pole is the unique term of lowest valuation at index $m$. After division by this constant the reversed coefficients give a monic degree-$(8-m)$ polynomial modulo 29 whose roots are the reductions of the integral conjugates. This follows by separating the factors $U-u^\sigma$ at the integral embeddings and $1-U/u^\sigma$ at the pole embeddings.

The possible finite factors are $U,U-1,g_4,g_8$, where $g_4,g_8$ are the irreducible factors of degree four and eight of $(L_{29}-1)/29$ modulo 29 listed in the [local octic calculation](closed-disks.md#an-equivalent-octic-equation). With multiplicities this gives 62 patterns over all $m=0,\ldots,8$. In each pattern put $\epsilon=\prod_{i=2}^{14}(s_i/s)^{c_i}$ for the unit class found above. We have
$$
S=s^m\epsilon\alpha^{29},\qquad \alpha\in\mathcal O_K.
$$

## A complete local test at 59

The prime 59 splits completely in $K$. Use $\xi=4$ of order 29 in $\mathbb F_{59}$. For each of the fourteen embeddings let $x$ denote the image of $s$. The degree-at-most-eight polynomial $S(T)=T^8h(1/T)$ must take one of the three values $0,\pm x^m\epsilon(x)$ at $x$. Its constant $a_8$, up to an overall sign, is either zero or $29^{-2m}\bmod59$ by the leading-coefficient formula. The zero polynomial is excluded by primitivity.

For each constant and each pattern the certificate enumerates all $3^8$ values at the first eight embeddings. The Vandermonde matrix for $T,\ldots,T^8$ there is invertible, so these and the constant determine every coefficient. Testing the other six embeddings is exhaustive. Exactly 45 of the 62 patterns survive. They are indexed by $0\le m\le8$ and $0\le b\le8-m$, where $b$ is the multiplicity of $1$. Their local logarithm at 29 equals that of $(1-s)^b$, a global unit since $L_{29}(1)=1$. In these classes the only primitive reductions of $S(T)$ at 59, allowing both overall signs, are $\pm T^m(1-T)^b$. Thus
$$
S=s^m(1-s)^b\alpha^{29},\qquad
\alpha\in\mathcal O_K,\qquad
\alpha(x)^{29}=\pm1\pmod{59}
$$
with the same sign at all fourteen embeddings. Here $\alpha(x)$ means reduction in the embedding with $s\mapsto x$. None of these $x$ is zero or one. The two projective reductions of $h$ now both have $8-m-b$ zeros at 0, $b$ at 1 and $m$ at infinity. In particular $29\mid a_8$ if and only if $59\mid a_8$, and then $59^{29}\mid a_8$.

## Heights by enumerating a trace ball

For $H\le3^{29}$ the fourteen real embeddings of the identity just obtained give
$$
\operatorname{Tr}_{K/\mathbb Q}(\alpha^2)
\le H^{2/29}\sum_{x=s_1,\ldots,s_{14}}
\left(\frac{1+x+\cdots+x^8}{x^m|1-x|^b}\right)^{2/29}<216.
$$
For the strict bound, the sum is convex in $(m,b)$, so it suffices to bound it at $(0,0),(8,0),(0,8)$. The [trace certificate](octic_trace.py) isolates all fourteen roots of $T^{14}L_{29}(1/T)$ in distinct rational intervals of length $1/1000$ by sign changes. Endpoint bounds and integer 29th roots bound the sum by less than 24 in each case.

Write $\alpha=\sum n_j(\xi^j+\xi^{-j})$ for $j=1,\ldots,14$. This is an integral basis by $1+\sum_j(\xi^j+\xi^{-j})=0$ and the monic triangular change of basis from powers of $\xi+\xi^{-1}$. The trace form is $29\sum n_j^2-2(\sum n_j)^2$ using the root-of-unity traces. For a prefix of length $k$, sum $a$ and sum of squares $c$, the necessary inequality at bound $B=215$ is
$$
29((2k+1)c-2a^2)\le(2k+1)B.
$$
At $k=14$ it is exact. Appending any coordinate increases the implied lower bound, by completing a square. At $k=1$ the inequality gives $29n_j^2\le3B$ after permuting coordinates. [Lean checks the pruning inequality, the coordinate bound and exactness at a leaf](OcticTrace.lean).

There are 4,082,993 integer vectors in the ball, including zero. Exactly 314 have the same nonzero 29th-power residue at all fourteen embeddings at 59. For all 45 pairs $(m,b)$ the program tests whether $s^m(1-s)^b\alpha^{29}$ has degree at most eight in $s$, first modulo the split prime 233 and then in $\mathbb Z[T]/(T^{14}L_{29}(1/T))$. The only primitive reversed degree-eight polynomials with positive leading coefficient and $H\le3^{29}$ are $U^{8-b}(U-1)^b$. Each is reducible. This proves the stated height exclusion. PARI independently gives the vector count by adding one to the first entry of `qfminim(29*matid(14)-matrix(14,14,i,j,2),215,0)`.

Run the two Python files from this directory with NumPy and python-flint. The full search includes the local checks. The geometric reduction and the enumeration itself are separate from the Lean inequalities.

~~~sh
python octic_descent.py
python octic_trace.py
~~~
