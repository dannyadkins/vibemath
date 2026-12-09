# Which Fermat degrees can coexist at exponent 29?

**Computer-assisted proof draft.** Assume that $\mathbb Q(2^{1/29})$ has odd class number. If $F_{29}$ has a closed point of degree 19, it has no closed point of degree six and at most one of degree twelve. In the latter case the degree-twelve field has exactly three places above two. Each completion is the unramified quartic extension of $\mathbb Q_2$. Any two of the three hyperelliptic projected logarithms together distinguish all degree-19 closed points. The existence of a degree-19 point is open.

## The common four-dimensional space

Use the differential coordinates of the [cyclic rank calculation](../sextic-points/rank29.md) for $A=A_2=\operatorname{Jac}(v^{29}=t(1-t)^2)$. Set
$$
 L=\operatorname{span}_{\mathbb Q_2}\log A(\mathbb Q),\qquad
 B=(L\cap\mathbb Z_2^{14})\bmod2 .
$$
The intersection is saturated in $\mathbb Z_2^{14}$, so $\dim_{\mathbb F_2}B=\dim_{\mathbb Q_2}L$. Dividing a rational logarithm by any power of two that leaves its coordinates integral gives a vector whose reduction lies in $B$. This also applies to differences of rational logarithms.

A degree-19 divisor $D$ consisting of a single closed point admits the [first departure calculation](degree-nineteen.md#the-remaining-degree-19-disk). Across all three masks and all four preimages of each mask, the six cyclic images have normalized pairwise differences spanning the same binary plane
$$
 U_0=\{0,2818,13399,16213\}.
$$
The standard class $G$ supplies the digit $g=11087$. A fitted local family member determines one further digit $e$, among $9812,7519,3640,13619$. These four digits come from the four lifts modulo four of the unique quadratic residue place $V$ of $Y=F_{29}/S_3$. They are the digits of $565\log(D(V))/2$, using the cyclic correspondence on the permutation fiber. The common rational log space contains
$$
 B_e=\langle U_0,g,e\rangle .
$$
Each candidate has dimension four and contains exactly one of the four displayed values of $e$. The published rank bound $\operatorname{rank} A(\mathbb Q)\le4$ forces $B=B_e$. In particular every degree-19 closed point selects the same lift of $V$ modulo four. This uses just the dimension bound and the rational classes already constructed. [Rank bound and sources](../sextic-points/README.md#independent-differences-in-a-residue-disk)

## The seven disks on the quotient symmetric square

Apply the sum of the cyclic correspondence to a rational divisor in $Y^{(2)}$. Use the [integral local parameters, cusp shifts and differential calculations](../sextic-points/rank29.md#the-same-rank-condition-excludes-degree-twelve). Write $F$ for the identity plus dual Cartier on the tangent coordinates of $A$ over $\mathbb F_2$. For a displacement at depth one with tangent image $t$, the logarithm divided by two reduces to $F(t)$. Indeed doubling the class and taking its digit at depth two has this effect. At depth $h\ge2$ a difference divided by $2^h$ has digit $t$. Multiplication by 565 preserves every binary tangent digit.

* At $2C,2W,C+W$ subtract the rational standard reference. The tangent rows for a double point are the first two differential coefficients in a uniformizer, taken up to an invertible triangular change of rows. For distinct points use the two constant rows. On each of the three two-dimensional tangent images, both the deep map and the shallow map followed by $F$ are injective and their images meet $B_e$ only at zero. Thus no first parameter difference from the reference can occur. This includes pairs ramified over two.
* At $C+U,W+U$ the two local points separate. After subtracting the rational standard term, the digit at the free lift is 9839 or 4930. Motion in the standard disk adds zero or $F(t)$ for its constant row $t$. All the resulting digits are outside each $B_e$.
* At $2U$ use the two elementary symmetric parameters $2a,2b$ of the displacements from the local center $u=1$. Let $z$ be the normalized log of the pair modulo four and $g_4$ the normalized rational log of $G$ at the same precision. The [symmetric power-sum identity](../sextic-points/rank29.md#the-same-rank-condition-excludes-degree-twelve) computes $z$ from $a,b\bmod4$, including repeated roots. For each of the sixteen pairs and each $B_e$, if $z\bmod2$ lies in $B_e$ then it equals either zero or $g$. In the former case $z/2\bmod2$ lies outside $B_e$. In the latter case $(z-g_4)/2\bmod2$ lies outside $B_e$. Both alternatives contradict saturation. Changing the common sign of the local integral leaves the test unchanged, since the constant term is its own negative modulo four and $g\in B_e$.
* At $V$ the four lifts give first formal-group digits $1044,10045,12986,4499$. Their images under $F$ are the four possible anchors $e$, so exactly one lift modulo four can occur. Subtracting the first raw digit from the next two gives independent tangent rows $9001,13998$. They span the entire deep tangent image, since these four first differences realize the two independent parameter directions on the smooth symmetric square at the unramified pair. Its intersection with each $B_e$ is zero. If two rational divisors reduced to the allowed lift, their first difference would occur at depth at least two and give a nonzero digit in this intersection. Thus the disk contains at most one rational divisor.

Consequently $Y^{(2)}(\mathbb Q)$ has at most four elements, including $2C,C+W,2W$. Every additional rational point $P$ of $Y$ would give the pair $C+P$, which neither equals a standard divisor nor reduces to $V$. Hence $Y(\mathbb Q)=\{C,W\}$. Every degree-six or degree-twelve closed point in question is a full permutation pullback under the [small-degree classification](higher-divisors.md). Above $V$ the ordered reduction has three distinct quartic places with multiplicity one. Each lifts over its unramified quartic ring by the étaleness of a divisor with distinct residue points. This proves the assertions about degrees and completions.

## Recovering a degree-19 divisor from two projections

Let $E_i$ be the three projected logarithms on $H:s^2+s=t^{29}$, ordered as in the [joint three-projection calculation](closed-disks.md). Every global degree-19 closed point agrees modulo four with the same local degree-twelve permutation fiber and fixed standard padding, since the anchor in $B$ specifies its lift modulo four. For distinct such divisors let $h\ge2$ be their first differing binary digit, so they agree modulo $2^h$. Let $v$ be the nonzero difference in the nineteen local parameters modulo $2^{h+1}$, divided by $2^h$.

The three hyperelliptic tangent images of $v$ lie in copies of the known line with primitive digit $8790$. The six cyclic tangent images lie in six copies of $B$. Reducing the nine tangent maps modulo these respective spaces leaves a common kernel with elements $0$, $\texttt{33326}_{16}$, $\texttt{475c3}_{16}$ and $\texttt{746e5}_{16}$, for every candidate $B$. Before reducing the hyperelliptic blocks modulo the allowed lines, the four kernel elements give distinct masks $000,110,011,101$ respectively, with the lowest bit indexing projection zero. In particular exactly two of the three projected differences have a nonzero digit at depth $h$. Equality of any two projected logarithms therefore implies equality of the closed divisors.

The [Python certificate](../sextic-points/degree19_compatibility.py) recomputes the spaces, residues, two-digit tests and the joint kernel. Run it with NumPy and python-flint from the parent notes directory.

    python sextic-points/degree19_compatibility.py

The geometric descent and the passage from rational divisors to the logarithm spaces are manuscript arguments.
