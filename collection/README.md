# Hodge Classes, Periods, and Arithmetic

An algebraic point can remember a great deal about the family it belongs to. On a curve, for instance, it can retain the entire Galois action on a finite cover. Yet even when an algebraic cycle varies genuinely in a family, its value at a single point can have finite order.

The two opening papers examine these possibilities. Their proofs use different local descriptions of a point. In the first, it is a root of a polynomial modulo a prime. In the second, it is a pair of real coordinates in a torus.

| Start here | Result |
|---|---|
| [Hilbert irreducibility along a sequence of Pisot units](iii/pisot/pisot.pdf) · 4 pages | One sequence in degrees $d\ge2$ works for every fixed cover, with height tending to zero. [Construction](iii/pisot/) |
| [Torsion outside the first Betti stratum](iv/betti-torsion/torsion.pdf) · 2 pages | In every codimension, a varying family with an empty first stratum has torsion of every sufficiently large order. [Example](iv/betti-torsion/) |

[History and credits](history.md) · [Download the repository](https://github.com/dannyadkins/vibemath/archive/refs/heads/main.zip)

## I. The Arithmetic of Hodge Classes

**Hodge–Tate weights from congruences.** How much of a characteristic-zero restriction can be seen on finite torsion? Theorem 9 of the surface paper studies polynomial identities on the Galois image at a fixed prime and their consequences for the Hodge–Tate cocharacter. [Paper, p. 15](../notes/abelian-varieties/surfaces/surfaces.pdf#page=15) · [Source](../notes/abelian-varieties/surfaces/surfaces.tex) · [Checks](../notes/abelian-varieties/CHECKS.md)

## II. Periods and Transcendence

**Algebraic independence of 1-periods.** The question is whether all polynomial relations among specified integrals can be computed from exact input. The algorithm assumes the dyadic Mumford–Tate equality for the indicated 1-motives and the period orbit lower bound. [Paper](../notes/abelian-varieties/periods/periods.pdf) · [Source](../notes/abelian-varieties/periods/periods.tex) · [Worked example](../notes/abelian-varieties/verification/decision/example.py)

## III. Uniformity in Arithmetic Geometry

**Specialization in degrees $d\ge2$.** The Pisot units also give points on curves that eventually preserve the full joint image at any **fixed finite set of primes**, simultaneously at all depths. [Corollary 2](iii/pisot/pisot.pdf#page=4) · [Source](iii/pisot/pisot.tex) · [Exact checks](iii/pisot/check.py)

**From Bombieri–Lang to Coleman's conjecture.** Assuming weak Bombieri–Lang over number fields, the paper derives finiteness of endomorphism rings in bounded dimension and field degree, with consequences for integral Tate maps and Frey–Mazur. [Paper](../notes/abelian-varieties/coleman/coleman.pdf) · [Source](../notes/abelian-varieties/coleman/coleman.tex) · [Formal scope](../notes/abelian-varieties/verification/)

## IV. Algebraic Cycles

**Exact orders in Chow groups.** Can a cycle have finite order at a point where its normal function has a discrete Betti fiber? The answer is yes, even over a rational base. The example concerns algebraic points in [Question 7.2 of Gao and Zhang, version 2](https://arxiv.org/pdf/2601.11805v2#page=22). [Paper](iv/betti-torsion/torsion.pdf) · [Source](iv/betti-torsion/torsion.tex) · [Checks](iv/betti-torsion/check.py)

[All earlier papers and the supplement](../notes/abelian-varieties/) · [Other notes](../README.md#notes) · [Credits and dates](history.md)
