# Integral tropical Hodge classes

[Paper · 34 pages](integral.pdf) · [Source](integral.tex) · [Checks](#reproducing-the-checks) · [Collection](../../)

A flat torus has two lattices in this problem. One specifies which translations identify points. The other specifies which directions are allowed in a polyhedral cycle. A period can have irrational direction, so even drawing a balanced graph with a prescribed winding can be subtle. Can an integral class be drawn exactly, without multiplying it to clear denominators?

**[Theorem 1](integral.pdf) answers this on every real translation torus.** In every degree, an integral diagonal homology class is represented by a balanced cycle with **signed integer weights** exactly when its real eigenwave vanishes. The construction keeps the given torus and the marked class. The vertex coordinates can be taken in the rational span of the period coordinates. No polarization or hard Lefschetz assumption enters here.

In degree one the eigenwave sends $\sum_i\gamma_i\otimes v_i$ to $\sum_i\gamma_i\wedge v_i$, where $\gamma_i$ are periods and $v_i$ integral directions. The test allows cancellation between different summands. [Page 12](integral.pdf#page=12) gives a family with a primitive generator of the kernel in every degree.

[Jihao Liu’s manuscript generated with Danus](https://jihaoliu.org/abs/2609.0006/) gives the rational torus result. The incidence chains, moments, logarithmic change of differential and periodic refinement here use methods from that work. The integral step is that **all positive moment coordinates already have rational range on integer chains**, while the ordinary coefficient sum remains integral. The paper concerns tropical cycles. It makes no claim of lifting them to algebraic cycles.

## Scope beyond tori

| Setting | Conclusion and inputs |
|---|---|
| Compact tropical manifolds with the integral matroidal charts and product ends of §6 | [Theorem 2](integral.pdf#page=2) gives saturation of the cycle image, including all torsion classes. Modulo $m$ every diagonal class has a representative balanced modulo $m$. |
| Same spaces with affine data rational up to one common scale | Corollary 4 gives the full integral eigenwave criterion. The spectral sequence has at most two columns for each exterior degree. |
| Same spaces admitting a rational Lefschetz class killed by the wave | Theorem 3 gives the full criterion for arbitrary real offsets. For the projective application, [Corollary 5](integral.pdf#page=3) explicitly assumes the cup-product input (CP) on a rational model, from [Amini–Piquerez, Theorem 1.4](https://arxiv.org/pdf/2007.07826v1#page=8). The one-scale case is independent of this input. |
| Products as in [Theorem 16](integral.pdf#page=22) | Integral correspondences realize the specified cohomology actions, including on torsion, precisely under the real wave commutation test. [Proposition 18](integral.pdf#page=23) requires the additional definiteness hypothesis (HR) for the numerical pairing. |
| Polarized tropical abelian varieties of positive dimension | [Theorems 21 and 23](integral.pdf#page=25) give an integral split embedding in a graph Jacobian inducing $m$ times the polarization for every sufficiently large $m$. The threshold depends only on dimension and polarization determinant. The retraction need not respect the polarization. |

## Checking the proof

1. [Pages 4–12](integral.pdf#page=4) resolve the incidence condition on a unimodular fan. Slicing may introduce an index on a filling cell. The original graph coefficients return with multiplier one. The marked cubes in Lemma 10 fix the normalization.
2. [Pages 12–19](integral.pdf#page=12) treat the ends and pass from local fillings to saturation. The affine coefficient algebra retains the constant terms. Its first differential measures the wave. Higher differentials vanish under the stated hypotheses.
3. [Pages 24–33](integral.pdf#page=24) use separate exterior products in the two lattices. The construction on the product with the dual torus retains the identity in each off-diagonal block. The final diagram result uses [Engel, de Gaay Fortman and Schreieder](https://arxiv.org/abs/2507.15704v4) and concerns compatible rooted graphs.

## A dimension check before determinants

In the [finite test on page 21](integral.pdf#page=21), first compare the dimensions of each source and target. The [first edition](https://github.com/dannyadkins/vibemath/blob/06d51703674a4d28c508abc64a7e9a2926586b5e/collection/iv/integral-tropical/integral.tex#L1771-L1775) omitted this step. A rectangular matrix rules out (HL) immediately.

For example, take the quotient of the plane by $(x,y)\mapsto(x+1,y)$ and $(x,y)\mapsto(x+y,y+1)$. Replacing $x$ by $x-y(y-1)/2$ turns the action into translations topologically. The unit square glues by integral affine maps and admits a compatible rational subdivision. Thus $h^{0,1}=2$. Only multiples of $dy$ are invariant covectors, so $h^{1,0}=1$. Duality gives $h^{1,2}=1$. The map from $H^{0,1}$ to $H^{1,2}$ therefore has one row and two columns. Corollary 4 applies independently of (HL).

## Reproducing the checks

Run in this directory with Python 3.10 or newer and Tectonic.

```sh
python3 -B curves.py
python3 -B fans.py
python3 -B periods.py
python3 -B lefschetz.py
tectonic --untrusted integral.tex
```

- [curves.py](curves.py) constructs formal segments in dimensions one through five and compares the four-dimensional list with [fourfold.json](fourfold.json). It checks all 2,489 signed segments in that list for balance, period jumps and displacement.
- [lefschetz.py](lefschetz.py) computes the cohomology dimensions for twenty nonzero shears and the translation case. It checks the preliminary dimension test alone.
- [fans.py](fans.py) tests 24 finite fan calculations modulo small primes. [periods.py](periods.py) tests the symmetric-period example in 35 cases through dimension seven.

From the repository root using the [pinned Lean 4.36.0 environment](../../../notes/abelian-varieties/verification/), run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/iv/integral-tropical/replay.sh
```

The [replay script](replay.sh) compiles [Filling.lean](Filling.lean), reports axioms for eleven statements and replays the module with `leanchecker`. These include the passage of isomorphisms to homology and a vanishing statement for maps lowering weight. The local geometry, sheaf arguments, spectral sequence construction and main theorems remain written mathematics.

Danny Adkins directs the project. OpenAI Codex developed the arguments, manuscript and checks.
