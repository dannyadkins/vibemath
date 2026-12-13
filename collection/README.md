# Hodge Classes, Periods, and Arithmetic

An algebraic point can remember a great deal about the family it belongs to. On a curve, for instance, it can retain the entire Galois action on a finite cover. Yet even when an algebraic cycle varies genuinely in a family, its value at a single point can have finite order.

The first two papers explain how to choose points in advance. Prescribing simple roots modulo small primes suffices for each fixed finite test. To capture the full adelic image of an abelian scheme, the second paper also arranges for pairs of conjugates to meet at a growing prime. The cycle papers show how much of the picture can change with integral coefficients.

| Start here | Result |
|---|---|
| [Hilbert irreducibility along a sequence of Pisot units](iii/pisot/pisot.pdf) · 4 pages | One sequence in degrees $d\ge2$ works for every fixed cover, with height tending to zero. [Construction](iii/pisot/) |
| [Pisot units with full adelic image](iii/adelic-pisot/adelic-pisot.pdf) · 9 pages | A different sequence preserves the full adelic image of every fixed abelian scheme over an open rational line over the rationals, eventually for each scheme. [Proof guide](iii/adelic-pisot/) |
| [Fields of definition of Betti strata](i/betti/betti.pdf) · 11 pages | The strata descend to the number field of the cycle family and polarization. [Proof guide](i/betti/) |
| [Integral cycle descent on ninefolds](iv/ninefold/ninefold.pdf) · 6 pages | A connected double cover eliminates an unbounded number of independent integral defects. [Construction](iv/ninefold/) |

[History and credits](history.md) · [Download the repository](https://github.com/dannyadkins/vibemath/archive/refs/heads/main.zip)

## I. The Arithmetic of Hodge Classes

**Fields of definition of Betti strata.** For the families of cycles in Gao and Zhang’s §7, the reduced strata are defined over the original number field. The argument computes local fiber dimension by geometric monodromy and gives [Conjecture 7.1 in v2](https://arxiv.org/pdf/2601.11805v2#page=22). [Paper](i/betti/betti.pdf) · [Source](i/betti/betti.tex) · [Proof guide](i/betti/)

**Hodge–Tate weights from congruences.** How much of a characteristic-zero restriction can be seen on finite torsion? Theorem 9 of the surface paper studies polynomial identities on the Galois image at a fixed prime and their consequences for the Hodge–Tate cocharacter. [Paper, p. 15](../notes/abelian-varieties/surfaces/surfaces.pdf#page=15) · [Source](../notes/abelian-varieties/surfaces/surfaces.tex) · [Checks](../notes/abelian-varieties/CHECKS.md)

## II. Periods and Transcendence

**A shuffle theorem for elliptic and higher genus integrals.** The formal period algebra admits free Lyndon coordinates under two geometric tests. For the actual integrals the paper assumes OpenAI’s joint period orbit bound, Theorem 7.3. The first page gives an example on $y^2=x^3-25x$. [Paper](ii/shuffle/shuffle.pdf) · [Source](ii/shuffle/shuffle.tex) · [Scope and Lean checks](ii/shuffle/)

**Algebraic independence of 1-periods.** The question is whether all polynomial relations among specified integrals can be computed from exact input. The algorithm assumes the dyadic Mumford–Tate equality for the indicated 1-motives and the period orbit lower bound. [Paper](../notes/abelian-varieties/periods/periods.pdf) · [Source](../notes/abelian-varieties/periods/periods.tex) · [Worked example](../notes/abelian-varieties/verification/decision/example.py)

## III. Uniformity in Arithmetic Geometry

**Specialization in degrees $d\ge2$.** The Pisot units also give points on curves that eventually preserve the full joint image at any **fixed finite set of primes**, simultaneously at all depths. [Corollary 2](iii/pisot/pisot.pdf#page=4) · [Source](iii/pisot/pisot.tex) · [Exact checks](iii/pisot/check.py)

**Simultaneous adelic specialization.** With the second sequence, the conclusion for abelian schemes is equality of the joint image at **all primes at once** over the point field. The starting degree depends on the scheme. [Theorem 2](iii/adelic-pisot/adelic-pisot.pdf) · [Source](iii/adelic-pisot/adelic-pisot.tex) · [Construction](iii/adelic-pisot/units.py) · [Lean scope](iii/adelic-pisot/lean/)

**From Bombieri–Lang to Coleman's conjecture.** Assuming weak Bombieri–Lang over number fields, the paper derives finiteness of endomorphism rings in bounded dimension and field degree, with consequences for integral Tate maps and Frey–Mazur. [Paper](../notes/abelian-varieties/coleman/coleman.pdf) · [Source](../notes/abelian-varieties/coleman/coleman.tex) · [Formal scope](../notes/abelian-varieties/verification/)

## IV. Algebraic Cycles

**Integral descent.** All degree-four rational classes on the ninefolds come from cycles over the rationals. Modulo torsion, the quotient of integral cohomology by cycle classes has exponent two and unbounded rank. [Paper](iv/ninefold/ninefold.pdf) · [Source](iv/ninefold/ninefold.tex) · [Checks](iv/ninefold/check.py)

**Exact orders in Chow groups.** Can a cycle have finite order at a point where its normal function has a discrete Betti fiber? The answer is yes, even over a rational base. The example concerns algebraic points in [Question 7.2 of Gao and Zhang, version 2](https://arxiv.org/pdf/2601.11805v2#page=22). [Paper](iv/betti-torsion/torsion.pdf) · [Source](iv/betti-torsion/torsion.tex) · [Checks](iv/betti-torsion/check.py)

[All earlier papers and the supplement](../notes/abelian-varieties/) · [Other notes](../README.md#notes) · [Credits and dates](history.md)
