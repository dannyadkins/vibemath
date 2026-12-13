# Hyperbolic volume multiplicities and the dilogarithm

[Paper · 19 pages](volumes.pdf) · [Source](volumes.tex) · [Arithmetic hypotheses](volumes.pdf#page=3) · [Collection](../../)

Filling the cusp of a hyperbolic three-manifold with one cusp gives infinitely many different volumes below the original one. How often can **one** volume recur? And can two volumes have irrational ratio? [Gromov asked both questions in 1979–80](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/129-1.pdf).

**Under point comparison (P) and finiteness (F)**, the multiplicity is bounded throughout $(0,V]$ for each $V$. In one bounded interval there are arbitrarily large algebraically independent sets of volumes of closed orientable three-manifolds. In particular some ratios are transcendental.

[Theorem 1](volumes.pdf) gives more. Choose a field $E\subset\mathbb C$ of transcendence degree at most $r$. At most $B(V,r)$ connected complete finite-volume hyperbolic three-manifolds without boundary have volume in $E$ at most $V$, up to isometry. The same bound works as $E$ varies, including for nonorientable manifolds. Take $E=\mathbb Q(v)$ for a single value. The relative version uses the coefficient field in §1, with weight width at most three **per system**. No effective value of the bound is given.

The bounded interval is essential. A hyperbolic knot complement has cyclic covers of every positive degree, obtained from its abelianization. Their volumes are the positive integer multiples of one volume. This unbounded set lies in a field of transcendence degree at most one.

## Which hypothesis gives which conclusion?

| Inputs in §2 | Consequence |
|---|---|
| Point comparison (P) | All polynomial relations on a finite tuple of Bloch–Wigner values at algebraic arguments follow from rational homogeneous linear ones. |
| (P) and finiteness (F) | Both answers, the uniform field bound and arbitrarily large algebraically independent lists in a bounded interval. |
| Group comparison (G) at just $(\zeta_{12},\zeta_{12}^5)$ | Two closed orientable manifolds with irrational volume ratio. Their invariant trace fields can be taken to be $\mathbb Q(i)$ and $\mathbb Q(\sqrt{-3})$. No finiteness input is needed here. |
| (P) and group comparison (G) | The five-term and conjugation relations suffice at algebraic arguments. The complex Bloch regulator on the rational Bloch group of the algebraic numbers is injective. The scissors statement for polyhedra requires algebraic vertices. |

The [December comparison preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf) is an external assumption. Theorem 7.6(ii) in setting U supplies (P) for the specified sums. [Appendix A](volumes.pdf#page=16) proves (F) itself by a rank test on logarithmic differentials from Theorem 7.6(i)–(ii), Lemmas 6.1 and 10.3 and §7 on the fixed dilogarithm powers. This bypasses any extension of Proposition 8.1 beyond its Shimura application. The separate (G) is the weight $-4$ consequence of Theorem 15.3. The uniform proof of both answers uses no (G). For the [separate proof of irrationality](volumes.pdf#page=12), (G) alone on the indicated pair suffices. The two coordinates are exchanged by the fifth power automorphism. The distribution identities for the dilogarithm recover the volume lines of the two imaginary quadratic fields.

## Checking the argument

1. [Pages 4–7](volumes.pdf#page=4) compute three comparison columns by integration. Moving the last entry fixes the logarithms. In a doubled tuple it differentiates the volume, even when the coefficient field is enlarged as in §1.
2. [Pages 8–9](volumes.pdf#page=8) cut by monomials to preserve the last Lie space. Fix at most $r$ independent sums and double the remaining shapes. The lower half-plane terms carry a minus sign, so every moving coordinate contributes the same strict sign to the complex Hessian. Each solution is isolated in its complex fiber.
3. [Pages 10–11](volumes.pdf#page=10) use a finite cover of the cusped parent. The ordered shapes recover the filling slopes up to sign. The cover need never extend over the filled manifold. Compactness gives finitely many parents with their prescribed length thresholds.

Build with `tectonic --untrusted volumes.tex`. Danny Adkins directs the project. OpenAI Codex developed and checked the written argument. No part of the comparison or volume proof is certified in Lean.
