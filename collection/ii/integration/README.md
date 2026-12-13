# Bit complexity of integration and exact tests for periods

[Paper · 11 pages](precision.pdf) · [Source](precision.tex) · [Near-pole example](precision.py) · [Repeated factors](components.py) · [Collection](../../)

A narrow peak in a rational function can fit between the points of a uniform grid. The first page gives an example whose poles approach the real axis exponentially quickly in the coefficient bit length. The algorithm locates the potential trouble spots, then subdivides near them and uses interpolation elsewhere.

**Approximation, Theorem 1.** Fix the number of variables, the degrees, the Boolean arrangement of the tests defining the domain and the number of coefficient slots. For each such format there is a deterministic algorithm with bit cost polynomial in the input length $L$ and requested precision $p$ for absolute error at most $2^{-p}$. The coefficients may be algebraic numbers of unbounded degree in dense encoding. The integral must be absolutely convergent, and the domain can be unbounded. The program and polynomial bound can depend on the format. This part uses established results.

**Exact computation, Theorem 4.** Assume the [fixed-format separation and description bounds](precision.pdf#page=6). Then equality, sign and computation of the full ideal of polynomial relations over the algebraic numbers for a tuple of fixed length take polynomial bit time. [Remark 6 of the decision paper](../period-decision/decision.pdf#page=10) gives the existence of these bounds for each fixed format under setting U of OpenAI’s comparison theorem. A program for a single format can incorporate the constants. The paper uses setting R to compute a bound from the format.

## Checking the proof

* [Pages 2–5](precision.pdf#page=2) control the analytic continuation of the section volumes. The subdivision uses the real parts of **all complex roots** of the exceptional polynomials. This includes roots very close to a real interval. The growth bound comes from regularity of the Gauss–Manin connection.
* [Pages 5–6](precision.pdf#page=5) account for interpolation error and the loss of precision from the rational weights. For improper integrals, chart selection by a minimum replaces a potentially large cover by small boxes.
* [Pages 7–10](precision.pdf#page=7) explain how a short lattice basis yields a defining list over the rationals. The trace pairing handles multiplicity. A finite expansion at a simple root recovers the desired geometric factor without constructing a splitting field.

## Reproduction

Run `python3 precision.py` and `python3 components.py` with assertions enabled. The first compares rational quadrature at 30, 42 and 56 bits with a rigorous arctangent evaluation and checks that the unsubdivided rule fails at each requested tolerance. The second recovers four reduced points in a length-eight algebra and distinguishes the two conjugate components by jets of order 32. These scripts test examples only.

[Separation.lean](Separation.lean) proves a real threshold test given a gap, a bound on a rounded linear form, a sufficient inequality for recovering a relation and a finite length estimate. The separation theorem, lattice reduction, integration and bit complexity are outside this formalization. From the repository root with the [pinned dependencies](../../../notes/abelian-varieties/verification/) built, run

```sh
cd notes/abelian-varieties/verification
lake env bash ../../../collection/ii/integration/replay.sh
```

The [replay](replay.sh) uses Lean 4.36.0 and `leanchecker`. Build the PDF with `tectonic --untrusted precision.tex`. Danny Adkins directs the project. OpenAI Codex developed the argument, manuscript and checks.
