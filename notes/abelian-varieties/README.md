# Abelian varieties and 1-periods

13 December 2026 · Research manuscripts for review

A bound on endomorphism discriminants connects the torsion and adelic results. The period algorithm uses two separate hypotheses on 1-motives and periods.

| Question | Result | Where to read it |
|---|---|---|
| Which endomorphism rings occur in bounded dimension and degree? | Finitely many integral rings, both over the ground field and over its algebraic closure. | [I, Theorem 1](coleman/coleman.pdf#page=1) |
| When does an isomorphism on torsion force an isogeny? | All exceptional levels for nonisogenous pairs divide a single integer. | [I, Corollary 3](coleman/coleman.pdf#page=1) |
| Can algebraic independence of 1-periods be decided? | An algorithm computes the entire ideal of polynomial relations over the algebraic numbers. | [II, Theorem 1](periods/periods.pdf#page=1) |
| How far can the integral Tate map fail at a finite level? | One integer annihilates the cokernel at every level, including prime powers and composite levels. | [I, Theorem 2](coleman/coleman.pdf#page=1) |
| Is the adelic index bounded for all abelian surfaces? | A uniform bound in the integral Mumford–Tate group over the field defining all geometric endomorphisms. | [III, Theorem 1](surfaces/surfaces.pdf#page=1) |

## I. From Bombieri–Lang to Coleman’s conjecture

[Paper](coleman/coleman.pdf) · [LaTeX](coleman/coleman.tex) · [Lean statements](verification/frey_mazur/formal/Chow.lean#L32-L57) · [Construction from sections](verification/frey_mazur/formal/Identities.lean#L76-L102)

Assume **weak Bombieri–Lang over number fields**. Fix bounds $g$ on the dimension and $d$ on the absolute degree of the ground field $K$. The bounds below work simultaneously for all such $K$ and all abelian varieties in these dimensions. No polarization or simplicity restriction is imposed.

The key step is to find a new short endomorphism. A point bound forces two marked polarized quotients of $A^4$ to coincide. If all the blocks of the resulting map belonged to the old span, the map would preserve a common lattice. The marking would then force it to be the identity. [Sections 2–4](coleman/coleman.pdf#page=3) give the lattice argument.

For $A,B$ over the same $K$, one positive integer $D=D(g,d)$ works for every $n\ge 1$. Every equivariant map $f:A[n]\to B[n]$ lifts after multiplication by $D$. Two different tests on the level are useful.

* If $\gcd(n,D)=1$, the restriction map from $\operatorname{Hom}_K(A,B)/n$ is an isomorphism.
* If $n\nmid D$ and $f$ is an isomorphism, **every** lift of $Df$ is a $K$-isogeny. This is the qualitative form of generalized Frey–Mazur. The conjectural numerical cutoff 17 for elliptic curves over $\mathbb Q$ remains open here.

[Section 5](coleman/coleman.pdf#page=6) constructs the uniform retraction. [Section 6](coleman/coleman.pdf#page=7) applies it to the graph of $f$.

[Theorem 5](coleman/coleman.pdf#page=8) gives a second proof and a simultaneous version. For instance, a Galois-equivariant map from **any** stable subgroup $H\subseteq A[n]$ into $B[n]$ extends to a $K$-homomorphism $A\to B$ after multiplication by $D$. If $H$ splits as an abstract direct summand, one can also arrange that an endomorphism of $A$ carries $A[n]$ into $H$ and acts on $H$ by $D$. The level-four example shows why exact equivariant splitting can fail.

[Theorem 6](coleman/coleman.pdf#page=9) bounds the additive index of the span of Galois in the commutant of $\operatorname{End}_K A$ at every level and on the full Tate module. This comparison of algebras applies in arbitrary dimension. Paper III treats the separate question of the index of the Galois group.

### Supplement to Paper I

[Effective uniformity from non-density over $\mathbb Q$](uniformity/uniformity.pdf) · [LaTeX](uniformity/uniformity.tex) · [Hypotheses and proof checks](CHECKS.md#effective-uniformity)

Assume an algorithm that computes a proper closed set containing all rational points of each smooth projective geometrically integral variety of positive dimension and general type over $\mathbb Q$.

* [Theorem 1 and Corollary 2](uniformity/uniformity.pdf#page=1) give computable point bounds for families whose positive-dimensional geometric subvarieties in each fiber are all of general type. In particular the bound for curves takes only genus and field degree as inputs. For general-type fibers alone, the second part of Theorem 1 bounds the degree of a proper hypersurface section containing the points.
* [Theorem 3](uniformity/uniformity.pdf#page=2) makes the multiplier in Paper I computable from dimension and field degree. No numerical Frey–Mazur threshold is given.
* [Corollary 5](uniformity/uniformity.pdf#page=5) computes a proper closed set for an individual variety over any number field.

The qualitative result in Paper I needs no algorithm. All point counts refer to one field at a time.

## II. Algebraic independence of 1-periods

[Paper](periods/periods.pdf) · [LaTeX](periods/periods.tex) · [Example](verification/decision/example.py)

The input consists of exact algebraic and topological data for marked smooth curves and abelian varieties, as specified in §1. Formal period identities bound the dimension of the comparison torsor from above. Consecutive finite Galois images give lower bounds. When an irreducible candidate meets the lower bound, elimination produces a Gröbner basis for the requested relations. The example with $2\pi i,\log 2,\log 3$ illustrates why a single early congruence layer can underestimate dimension.

The proof assumes the **dyadic Mumford–Tate equality for the indicated 1-motives** and the **period orbit lower bound**. It proves termination under those hypotheses. The accompanying programs implement the finite examples. No practical runtime bound is claimed for the general algorithm.

[Theorem 2](periods/periods.pdf#page=2) gives an arithmetic application. Under the dyadic Mumford–Tate equality one can compute the group in the given Betti basis and the least field $E$ giving connected monodromy. For a prescribed finite set of primes satisfying the same equality, the exact joint image is determined by algebraic equations and one joint congruence table. This calculation uses only Betti diagrams and finite Galois actions. With the period lower bound, $E$ also equals $K(P)\cap\overline{\mathbb Q}$ for the **full** comparison matrix $P$. In [the example at 2 and 13](periods/periods.pdf#page=11), the two projections are full and the joint image has index 12 in their product.

## III. Adelic uniformity for abelian surfaces

[Paper](surfaces/surfaces.pdf) · [LaTeX](surfaces/surfaces.tex) · [Local calculation](verification/kisin/casimir.py)

The global hypothesis **(D)** bounds ordinary homology trace discriminants in every bounded dimension and field degree. Paper I derives (D) from weak Bombieri–Lang. The local symmetric-cube exclusion in Theorem 2 is independent of (D).

[Theorem 8](surfaces/surfaces.pdf#page=13) gives a separate proof and a higher-dimensional version. Let $A/E$ be semistable of dimension $g\ge 2$ over a finite extension of $\mathbb Q_p$ of absolute ramification index $e$. For $p>2g+1$ and $p-1>2e$, the action on $A[p]$ cannot normalize a conjugate of $d\operatorname{Sym}^{2g-1}(\mathfrak{sl}_2)$, even on the subgroup fixing a compatible tower of $p$-power roots of a uniformizer. The proof uses the trace pairing to split the lattice. It gives a local restriction in all these dimensions. The global index theorem concerns surfaces.

For a surface $A/K$, put $K_{\rm end}$ equal to the field of definition of all geometric endomorphisms. On the actual integral homology lattice the claim is

$$
[M_A(\widehat{\mathbb Z}):\rho_A(G_{K_{\rm end}})]\le B(d),\qquad [K:\mathbb Q]\le d.
$$

Here $M_A$ is the Mumford–Tate group. The target varies with $A$. The statement includes CM surfaces, products and arbitrary polarization types. For geometric endomorphism ring $\mathbb Z$, the field is already $K$ and the large-prime image contains the symplectic group.

## An application in every dimension

[Corollary 12 of Paper III](surfaces/surfaces.pdf#page=18) concerns all abelian varieties of dimension $g$ over number fields of degree at most $d$. Suppose that in a single basis the entire image on $A[N]$ consists of scalar multiples of $m$th symmetric powers of $s$ by $s$ matrices, where $m,s\ge2$ and $\binom{s+m-1}{m}=2g$. Then $N$ divides a single positive integer depending only on $g,d$. For threefolds this covers both fifth symmetric powers in rank two and symmetric squares in rank three. This statement does not assume weak Bombieri–Lang or (D).

The proof uses a [criterion for tensor stabilizers](surfaces/surfaces.pdf#page=17). At a fixed prime, [Theorem 9](surfaces/surfaces.pdf#page=15) transfers polynomial congruences on a Galois image to the Hodge–Tate cocharacter with a bounded loss of precision. [Corollary 10](surfaces/surfaces.pdf#page=16) treats the rank-two case separately with an explicit polynomial in the characteristic coefficients.

## Evidence and dependencies

[External theorems and proof checks](CHECKS.md) · [Lean scope and replay instructions](verification/README.md) · [Geometric inputs to the Lean proof](verification/GEOMETRY.md)

The manuscripts and code were developed with OpenAI Codex. The results are conditional on the stated inputs and await independent mathematical review. The formal proofs cover implications and selected calculations. The three papers and supplement have no end-to-end Lean verification.
