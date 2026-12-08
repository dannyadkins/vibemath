# Icosahedral reciprocity over the rationals

The four-page paper proves the all-place strong Artin conclusion for every irreducible representation of every A₅ Galois extension of ℚ under Artin holomorphy. The Lean project checks the finite calculations and the deduction from explicitly stated mathematical inputs.

## Reproduce

Use Lean 4.36.0, selected by the included toolchain file. With Elan installed, run these commands from this directory.

~~~sh
lake exe cache get $(awk '/^(public )?import Mathlib[.]/ {print $NF}' Icosahedral/*.lean | sort -u)
lake build Icosahedral
lake env lean Audit.lean
for mod in Characters Group Descent Holomorphy Representations Reciprocity AllFields
do
  lake env leanchecker --verbose "Icosahedral.$mod" || exit 1
done
~~~

The manifest pins mathlib and its dependencies. The final loop replays the project modules one at a time against their imports.

## Theorems and assumptions

Icosahedral/AllFields.lean contains the theorem Icosahedral.allA5. Its quantifiers include a number field, an isomorphism of its Galois group with mathlib's alternating group on five letters, and an arbitrary irreducible complex representation of that Galois group. The conclusion asks for a unique cuspidal object with the same local parameter at every rational prime and at infinity.

The model of automorphic representations and local parameters is abstract. Theory supplies the two-dimensional converse and all-place matching, the functorial transfers, the Rankin–Selberg pole law, and strong multiplicity one. FieldRestriction supplies local Galois parameters and their invariance under equivalence. ArtinPoleLaw supplies the finite-image bound and the Brauer–Hecke self-pole formula. BinaryReduction supplies the binary lifts, the five representations with the given traces, and the compatibility of their local parameters with the normalized operations. The paper establishes the required interpretation using the cited classical results. These inputs are hypotheses of the Lean theorem. Their adelic constructions and proofs would be required for an end-to-end formalization.

Holomorphy.lean preserves the supplied definitions of the Artin Euler product and of ArtinHolomorphy.Statement. The statement is a hypothesis of allA5.

Group.lean enumerates actual even permutations, verifies their partition into conjugacy classes, and computes the character Gram matrix over all 60 elements. Characters.lean checks the symmetric-power trace polynomials, scalar cancellation, character identities, and both signatures. Representations.lean uses Maschke's theorem and actual complex representations to derive irreducibility and exhaustion from the character values. Descent.lean proves that the companion factors through the scalar extension, with common determinant and finite image. Reciprocity.lean derives unique cuspidality from the local transfer and pole identities.

The axiom audit lists foundational axioms used by compiled proof terms. Mathematical hypotheses, including Artin holomorphy and the transfer theorems, occur in theorem types and are visible in the source.
