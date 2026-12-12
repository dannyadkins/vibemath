# The geometric inputs to the Coleman proof

[Paper I](../coleman/coleman.pdf) · [Lean statements](frey_mazur/formal/Siegel.lean#L83-L130) · [Verification guide](README.md)

This note explains the intended mathematical interpretation of `Coleman.Siegel.Inputs`. The constructions below are **outside Lean**. They are relevant to the quantitative route using `Count`. The proof in the main text of Paper I uses a qualitative point bound and works directly with marked quotients.

## 1. The period lattice

For each number field $K$ choose an embedding of its algebraic closure into $\mathbb C$. The [formal objects](frey_mazur/formal/Transfer.lean#L521-L535) are proper geometrically integral group schemes over a field of characteristic zero. Such a group is an abelian variety. Its complex points form a compact connected complex Lie group.

[Cross.uniform](frey_mazur/formal/Cross.lean#L32-L76) gives a real covering homomorphism with integral period lattice. Even when the chosen coordinates are arbitrary, the covering identifies the real vector space with the ordinary Lie algebra by a real linear isomorphism. Lift one covering through the other, fixing zero. Uniqueness makes the two lifts inverse and additive, and continuity gives real linearity. Transport the complex structure through this identification.

To realize [Hodge.System](frey_mazur/formal/Hodge.lean#L11-L23), choose a polarization over $K$ on each object. Its Riemann form in these coordinates gives the matrix in [Riemann.Data](frey_mazur/formal/Riemann.lean#L52-L58), with the sign chosen for positivity. The lift of an algebraic homomorphism is complex linear. Conversely, a complex linear map taking periods to periods descends to a holomorphic homomorphism. Algebraicity follows by GAGA, and homomorphisms of abelian varieties over an algebraically closed field are unchanged under algebraically closed extension. This gives a geometric homomorphism over $\overline K$.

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

Finally, [Forms.Hyperbolic](frey_mazur/formal/Forms.lean#L148-L153) ranges over integral quotients of each chart and their fraction fields. Each positive-dimensional subvariety is of general type by [Brunebarbe, Theorem 1.6](https://arxiv.org/pdf/1606.03972#page=2). The pluricanonical sections and valuation calculation of [Paper I, Appendix A](../coleman/coleman.pdf#page=8) give the two families of coefficients in [Forms.Big](frey_mazur/formal/Forms.lean#L110-L114). The dimension-zero case uses its algebraic alternative.

These are the intended sources of the geometric hypotheses. An end-to-end formalization would have to construct these data and prove the relevant identifications in Lean. The separate quantitative counting proposition also remains an input.
