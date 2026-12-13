# Hodge Classes, Periods, and Arithmetic

Which arithmetic information survives when a family is evaluated at a single algebraic point? When can an integral tell two algebraic objects apart? These notes study both questions through the action of Galois groups on cohomology.

**Start with [Hilbert irreducibility along a sequence of Pisot units](iii/pisot/pisot.pdf).** One sequence, chosen before the cover, eventually preserves every fixed finite Galois quotient. The points have height tending to zero and occur in every degree. The proof takes four pages. [Source](iii/pisot/pisot.tex) · [Construction and checks](iii/pisot/) · [Revision history](history.md)

## I. The Arithmetic of Hodge Classes

**Hodge–Tate weights from congruences.** How much of a characteristic-zero restriction can be seen on finite torsion? Theorem 9 of the surface paper studies polynomial identities on the Galois image at a fixed prime and their consequences for the Hodge–Tate cocharacter. [Paper, p. 15](../notes/abelian-varieties/surfaces/surfaces.pdf#page=15) · [Source](../notes/abelian-varieties/surfaces/surfaces.tex) · [Checks](../notes/abelian-varieties/CHECKS.md)

## II. Periods and Transcendence

**Algebraic independence of 1-periods.** The question is whether all polynomial relations among specified integrals can be computed from exact input. The algorithm assumes the dyadic Mumford–Tate equality for the indicated 1-motives and the period orbit lower bound. [Paper](../notes/abelian-varieties/periods/periods.pdf) · [Source](../notes/abelian-varieties/periods/periods.tex) · [Worked example](../notes/abelian-varieties/verification/decision/example.py)

## III. Uniformity in Arithmetic Geometry

**Specialization in every degree.** The Pisot units also give points on curves that eventually preserve the full joint image at any **fixed finite set of primes**, simultaneously at all depths. [Corollary 2](iii/pisot/pisot.pdf#page=4) · [Source](iii/pisot/pisot.tex) · [Exact checks](iii/pisot/check.py)

**From Bombieri–Lang to Coleman's conjecture.** Assuming weak Bombieri–Lang over the rationals, the paper derives finiteness of endomorphism rings in bounded dimension and field degree, with consequences for integral Tate maps and Frey–Mazur. [Paper](../notes/abelian-varieties/coleman/coleman.pdf) · [Source](../notes/abelian-varieties/coleman/coleman.tex) · [Formal scope](../notes/abelian-varieties/verification/)

## IV. Algebraic Cycles

A first example is the graph of a homomorphism between abelian varieties. Its action on torsion is easy to define. Recovering a homomorphism from an equivariant map on torsion is subtler. The conditional integral Tate theorem in the [Coleman paper](../notes/abelian-varieties/coleman/coleman.pdf) gives a single multiplier for this recovery at every finite level. [Geometric inputs](../notes/abelian-varieties/verification/GEOMETRY.md)

[All earlier papers and the supplement](../notes/abelian-varieties/) · [Other notes](../README.md#notes) · [Credits and dates](history.md)
