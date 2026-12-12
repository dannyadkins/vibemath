# The geometric inputs to the Coleman proof

[Paper I](../coleman/coleman.pdf) · [Lean statements](frey_mazur/formal/Chow.lean#L32-L57) · [Verification guide](README.md)

The two arguments of [Chow.coleman](frey_mazur/formal/Chow.lean#L47-L51) are a counting principle for fixed charts and the geometric data in [Chow.Inputs](frey_mazur/formal/Chow.lean#L32-L38). The geometric data consist of Riemann forms with a common Galois action on their pairing values, and charts for principal forms with the required general-type property. Sections 1–3 describe these inputs. Section 4 gives the deduction of the point bound from weak Bombieri–Lang. These constructions remain outside Lean. Section 5 describes the algebraicity argument checked in Lean. Section 6 gives a second route to the forms. The formal proof there starts from normalized sections and their addition identities.

## 1. The period lattice

For each number field $K$ choose an embedding of its algebraic closure into $\mathbb C$. The [formal objects](frey_mazur/formal/Transfer.lean#L521-L535) are proper geometrically integral group schemes over a field of characteristic zero. Such a group is an abelian variety. Its complex points form a compact connected complex Lie group.

[Cross.uniform](frey_mazur/formal/Cross.lean#L32-L76) gives a real covering homomorphism with integral period lattice. Even when the chosen coordinates are arbitrary, the covering identifies the real vector space with the ordinary Lie algebra by a real linear isomorphism. Lift one covering through the other, fixing zero. Uniqueness makes the two lifts inverse and additive, and continuity gives real linearity. Transport the complex structure through this identification.

To realize [Criterion.Forms](frey_mazur/formal/Criterion.lean#L15-L23), choose a polarization over $K$ on each object. Its Riemann form in these coordinates gives the matrix in [Riemann.Data](frey_mazur/formal/Riemann.lean#L52-L58), with the sign chosen for positivity. The lift of an algebraic homomorphism is complex linear. Conversely, the maps of real period spaces commuting with the complex structures and carrying periods to periods come from geometric homomorphisms. Section 5 supplies this last step in the construction of [Hodge.System](frey_mazur/formal/Hodge.lean#L11-L23).

The remaining field in the structure is simultaneous equivariance. The [evaluation](frey_mazur/formal/PeriodForm.lean#L24-L31) on two points represented by $x/n,y/n$ is the class of $E(x,y)/n$ in $\mathbb R/\mathbb Z$, with $E$ the integral Riemann form. Under the usual exponential identification this is the polarized Weil pairing, up to a consistent sign. For fixed $\sigma$ and $n$, multiplication by any integral lift of the cyclotomic character modulo $n$ acts on every such value. This supplies one function for every object, including those with a nonprincipal initial polarization.

## 2. Descent of an arbitrary principal form

There is a field-of-definition issue in [Siegel.Charts](frey_mazur/formal/Siegel.lean#L83-L90). Its input can be **any** principal Riemann form on the complex torus. It is not given over $K$. The chart coordinates have to be fixed by every Galois element fixing the full level. Here is a direct argument for every integer level $m>2$.

Let $A$ have positive dimension and write $L=K(A[m])$. A principal Riemann form gives a geometric polarization $\lambda:A\to A^\vee$ by the Riemann bilinear relations and invariance of homomorphisms under algebraically closed extension. Put $H=\operatorname{Hom}_{\overline K}(A,A^\vee)$, a free integral lattice of finite rank. The Galois image on $H$ is finite because each element of a finite basis is defined over a finite extension.

For $\sigma\in G_L$ the action on $A[m]$ is trivial, and the action on $A^\vee[m]$ is scalar $\chi_m(\sigma)$ by the perfect duality pairing. Since a morphism killing $A[m]$ factors through $[m]$, the reduction of $H$ modulo $m$ embeds equivariantly into the torsion Hom group. Thus the integral matrix $U$ of $\sigma$ on $H$ is scalar modulo $m$.

Choose any polarization defined over $K$, for instance from a projective embedding. This gives a nonzero fixed vector in $H$. Dividing its coordinates by their greatest common divisor gives a primitive fixed vector $v$ because $H$ is torsion free. Apply an integral linear functional taking $v$ to $1$. The scalar is therefore $1$ modulo $m$, even when $m$ is composite.

The action is now trivial by finite-order congruence rigidity. A coordinate proof appears in [Rigidity.lean](descent/Rigidity.lean). For any $x\in H$ bound the absolute values of a given coordinate along its finite orbit by an integer $b$. The same coordinate of $y=(Ux-x)/m$ is bounded along its orbit by $2b/m$. Induction on $b$ shows that this coordinate of $U^i y$ is constant. Periodicity of $U^i x$ then forces the constant to be zero. Applying this to every coordinate gives $Ux=x$.

It follows that $\lambda$ is defined over $L$ and $\mu_m\subset L$. The argument uses descent of the polarization homomorphism. A line bundle representing it over $L$ is unnecessary.

## 3. The charts

For an input bound $h$ choose one prime $m>12\cdot32h$ with $m>2$. For dimensions $1$ through $32h$ take finite affine covers of the fine moduli varieties of principally polarized objects with symplectic level $m$ over the cyclotomic field. Use a separate index for each dimension and chart. Include the conjugate presentations for the choices of primitive root as necessary, and a rational singleton for dimension zero. Embed the charts as closed affine sets and add zero coordinates to obtain a common ambient dimension.

By §2 each principal form admits a symplectic marking over the full torsion field. Choose any such marking and a chart containing the corresponding point. These coordinates satisfy the equations and the fixedness condition. Equality of coordinates including the chart index gives an isomorphism of marked objects over the algebraic closure. Its lift gives the integral complex linear isometry in [Siegel.Match](frey_mazur/formal/Siegel.lean#L19-L25). No functorial choice of a marking is needed. The separate [ordering argument](frey_mazur/formal/Ordering.lean) records the marking information used later.

Finally, [Forms.Hyperbolic](frey_mazur/formal/Forms.lean#L148-L153) ranges over integral quotients of each chart and their fraction fields. Each positive-dimensional subvariety is of general type by [Brunebarbe, Theorem 1.6](https://arxiv.org/pdf/1606.03972#page=2). The pluricanonical sections and valuation calculation of [Paper I, Appendix A](../coleman/coleman.pdf#page=10) give the two families of coefficients in [Forms.Big](frey_mazur/formal/Forms.lean#L110-L114). The dimension-zero case uses its algebraic alternative.

## 4. The point bound for fixed charts

[FixedCount](frey_mazur/formal/Charts.lean#L10-L18) fixes a finite family of systems of equations over $\overline{\mathbb Q}$ and the number of copies of each chart. It then asks for a function $B(s)$ bounding the number of rational points in each individual field of absolute degree at most $s$. The field in [Capped](frey_mazur/formal/Level.lean#L103-L109) is taken over the field generated by the empty set over $\mathbb Q$, hence over the prime field. The ambient algebraic closure of a number field can be identified with $\overline{\mathbb Q}$ using [the coefficient identification](frey_mazur/formal/Constants.lean#L80-L82) in the statement. This preserves degrees.

Here is the deduction from weak Bombieri–Lang used to interpret this input. For each irreducible positive-dimensional closed subvariety of a chart, take its coordinate domain and function field in `Forms.Hyperbolic`. The algebraic alternative in `Big` is impossible. The invertible Jacobian gives a frame of derivations on the function field. In its dual volume frame the coefficients $c,c z_1,\ldots,c z_n$ define rational pluricanonical forms. On a smooth projective model, [AtCenter](frey_mazur/formal/Forms.lean#L11-L15) at a prime divisor expresses each as a sum of products of regular top forms with regular coefficients at its generic point. Thus none has a divisorial pole. They extend globally by normality. Their ratios contain a transcendence basis, so the pluricanonical system has image of dimension $n$. This gives general type for every such subvariety.

By Noetherianity the zero loci descend to one number field $k_0$. Enlarge it to define their finitely many geometric components. For points in a field $E$ of absolute degree at most $s$, work in the compositum $E k_0$, of degree at most $s$ over $k_0$. Apply [Abramovich–Voloch, Theorem 1.7](https://nyjm.albany.edu/j/1996/2-2.html) as in [Paper I, §1](../coleman/coleman.pdf#page=2) to the fixed positive-dimensional components and take the maximum over possible degrees. Zero-dimensional components contribute at most their number of geometric points. The [extra coordinate](frey_mazur/formal/Union.lean#L11-L18) labels disjoint copies by distinct integers. Adding the bounds over the fixed list of copies gives $B(s)$. This deduction uses no uniformity across different systems of equations.

Here is the field-degree step in more detail. Fix a positive-dimensional component $X$ over $k_0$ and an extension $F/k_0$ of degree at most $s$. Replace $F$ by the field generated over $k_0$ by the points in $X(F)$. This leaves the set of points unchanged. If it is nonempty, at most $s$ points suffice to generate this field. Start with $k_0$ and add a point outside the current field as long as possible. Each strict increase multiplies the degree by at least two. Pad the tuple by repetition to length $s$.

Write $e=[F:k_0]$. The $e$ conjugate tuples are pairwise distinct. Let $U$ be the open subset of $(X^s)^e$ where the $e$ tuples are distinct. Its free permutation quotient carries the family
$$
(U\times X^e)/\mathfrak S_e\longrightarrow U/\mathfrak S_e
$$
with simultaneous permutation of the factors. Each geometric fiber is $X^e$, again geometrically Mordellic as in the proof of [Abramovich–Voloch, Theorem 1.7](https://nyjm.albany.edu/j/1996/2-2.html). The conjugate tuples define a $k_0$-point of the base. Appending the corresponding conjugate of any $Q\in X(F)$ to each tuple gives a $k_0$-point in that fiber, injectively in $Q$ since the tuples distinguish the embeddings. Their Theorem 1.5 bounds the number of such points uniformly over the base. For fixed $s$ there are only $s$ possible values of $e$. This argument never counts the union of points over different fields.

Alternatively [FixedCount.ofCount](frey_mazur/formal/Charts.lean#L73-L95) formally derives this input from [Count](frey_mazur/PointInput.lean#L106-L107), the quantitative hypothesis in Appendix A. Neither counting principle is proved unconditionally here.

## 5. A criterion using the graph on torsion points

The variant [Criterion.Inputs](frey_mazur/formal/Criterion.lean) replaces the algebraicity premise in §1 with a dimension estimate. The complex structure in this variant is [multiplication by $i$ transported by the derivative of the covering](frey_mazur/formal/Differentiation.lean#L54-L60). Lean proves that algebraic homomorphisms commute with it.

A [map of period spaces](frey_mazur/formal/GraphMap.lean#L12-L15) is real linear, carries periods to periods and commutes with the two complex structures. It defines a holomorphic homomorphism $f:A(\mathbb C)\to B(\mathbb C)$ of compact complex tori. Take the pairs $(x,f(x))$ with $x$ torsion. Both coordinates are algebraic over $K$ because the torsion of each order is finite over $K$. Let $Z$ be their reduced Zariski closure over $\overline K$. The required [dimension bound](frey_mazur/formal/Zariski.lean#L24-L25) is $\dim Z\le\dim A$.

A classical proof of the bound starts with the graph of $f$, which is closed analytic in the projective variety $A_{\mathbb C}\times B_{\mathbb C}$. By [Chow’s theorem](https://www.jmilne.org/math/CourseNotes/AG.pdf#page=174) it is algebraic, of dimension $\dim A$. The torsion pairs remain Zariski dense in $Z_{\mathbb C}$. Indeed, on an affine chart over $\overline K$, write a complex polynomial vanishing on the pairs as a finite sum of polynomials over $\overline K$ multiplied by scalars linearly independent over $\overline K$. Each coefficient polynomial vanishes on every pair in that chart. Thus $Z_{\mathbb C}$ is contained in the graph. Dimension is unchanged by extension of the ground field, which gives the estimate.

[Chow.dimension](frey_mazur/formal/Chow.lean#L14-L18) proves the needed bound directly. This is a special case for maps of period spaces. The proof does not assume an algebraization theorem for general analytic subvarieties.

* On an affine open of the target, pull back $g+1$ regular functions to the compact source of dimension $g$. [Meromorphic.lean](frey_mazur/formal/Meromorphic.lean) expresses them locally by fractions. The transition to another open uses a common denominator.
* For monomials of individual degrees below $d$ there are $d^{g+1}$ coefficients. Evaluation on $b$ grids of $n^g$ points has a nonzero kernel when $bn^g<d^{g+1}$. [Sampling.lean](frey_mazur/formal/Sampling.lean) combines this count with analytic bounds on the grids. [Peak.dependence](frey_mazur/formal/Peak.lean#L70-L86) uses compactness and the overlap estimates to obtain a polynomial relation.
* [Coefficients.descend](frey_mazur/formal/Coefficients.lean) applies a linear functional over the ground field that is nonzero on one coefficient. This preserves the relation on algebraic points. [Vanish.on_hull](frey_mazur/formal/Vanish.lean) extends vanishing to their Zariski closure. [BoundedDim.closed](frey_mazur/formal/BoundedDim.lean) deduces the dimension bound from dependence on each affine open.

Applied to the graph, [Realization.algebraic](frey_mazur/formal/Realization.lean#L39-L44) and [Zariski.algebraic](frey_mazur/formal/Zariski.lean) recover a geometric homomorphism with the prescribed action on periods. [Chow.algebraic](frey_mazur/formal/Chow.lean#L20-L21) packages the resulting statement.

## 6. Constructing the forms from algebraic sections

[Identities.Inputs](frey_mazur/formal/Identities.lean#L76-L83) replaces the forms of §1 by explicit data on each abelian variety. This section verifies the existence of those data on paper. The marked charts in §3 are still needed for the resulting system. They work for arbitrary principal forms.

**Even coordinates.** Fix an abelian variety $A/K$ and a very ample bundle $N$ over $K$. Set $L=N\otimes[-1]^*N$. The sections
$$
q_s=s\otimes[-1]^*s,\qquad s\in H^0(A,N),
$$
are invariant under the symmetry interchanging the two factors. Take a basis $(q_i)$ of their $K$-linear span from among these sections, starting with a section nonzero at the origin. They have no common zero. For any complex point $x$, a section of $N$ over $K$ can be chosen nonzero at $x$ and $-x$, by avoiding the union of two proper linear subspaces over the infinite field $K$. If $x\ne0$ the same holds inside the space of sections vanishing at $0$, by very ampleness and scalar extension. Thus the coordinates separate $0$ from every other point. This also covers dimension zero, where separation is vacuous.

**Normalization.** For each $x$, use the first nonvanishing index $\nu(x)$ and the frame $e_x=q_{\nu(x)}(x)$ of $L_x$. Write $X_i(x)=q_i(x)/e_x$. Index $W$ by all $K$-sections $w$ of $L^{\otimes2}$ and put $W_w(x)=w(x)/e_x^2$. The frames at $x$ and $-x$ correspond under symmetry. Thus $X(-x)=X(x)$ and the index depends only on the support. The nonvanishing loci $D_i$ are defined over $K$. On $D_i$ the ratios $X_j/X_i$ and $W_w/X_i^2$ are the regular functions $q_j/q_i$ and $w/q_i^2$. Restricting to affine opens of $D_i$ gives [Ground.Regular](frey_mazur/formal/Ground.lean#L20-L22). These are exactly the conditions on [Kummer.Coordinates](frey_mazur/formal/Kummer.lean#L13-L28). Individual normalized coordinates need not be continuous at a change of index.

**Addition.** Write $m(x,y)=x+y$, $d(x,y)=x-y$ and $p_i$ for projection to factor $i$. Apply [the theorem of the cube in the form of Milne, Corollary 5.3](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=28) to $p_1,p_2,-p_2$. Symmetry of $L$ gives an isomorphism over $K$
$$
m^*L\otimes d^*L \simeq p_1^*L^{\otimes 2}\otimes p_2^*L^{\otimes 2}.
$$
Define $b(x,y)$ as the scalar by which this isomorphism takes $e_{x+y}\otimes e_{x-y}$ to $e_x^2\otimes e_y^2$. It is nonzero. Scale the isomorphism by a constant in $K^\times$ so that $b(0,0)=1$. The section $m^*q_i\otimes d^*q_j$ then has an expansion in a finite sum of exterior products of $K$-sections of $L^{\otimes2}$ by the degree-zero Künneth formula. In the chosen frames this says
$$
b(x,y) X_i(x+y) X_j(x-y)=\sum_k W_{f_k}(x) W_{g_k}(y).
$$
The indexing of $W$ absorbs the coefficients. This supplies [Addition.Formula](frey_mazur/formal/Addition.lean#L10-L14) without any choice of theta structure.

**Formal consequence.** [Identities.Data.natural](frey_mazur/formal/Identities.lean#L23-L48) derives algebraicity and Galois equivariance of the scalar on algebraic points. [Cubical.realize](frey_mazur/formal/Cubical.lean) and [Automorphy.forms](frey_mazur/formal/Automorphy.lean) give integral positive forms with a common action on pairing values. The final [Coleman and Tate statements](frey_mazur/formal/Identities.lean#L92-L102) use this construction, the charts and the qualitative count. Existence of the sections and the line bundle isomorphism above remains external to Lean.
