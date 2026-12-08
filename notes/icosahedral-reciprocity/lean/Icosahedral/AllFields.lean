module

public import Icosahedral.Representations
public import Icosahedral.Reciprocity
public import Icosahedral.Descent

/-! The final theorem quantifies over actual A₅ Galois extensions and all irreducible
complex representations of their Galois groups. Local parameters and the adelic
interpretation of the cited analytic results are explicit inputs. -/
@[expose] public section
namespace Icosahedral

abbrev Packet (P : QPlace → ℕ → Type) := (n : ℕ) × ((v : QPlace) → P v n)

def HasReciprocity {P O} (T : Theory P O) (x : Packet P) : Prop :=
  ∃! a : T.isoRep x.1, T.cusp a ∧ T.localAt a = x.2

/-- The local restriction of a finite Galois representation, up to isomorphism.
The sigma type keeps its actual vector-space dimension in the conclusion. -/
structure FieldRestriction (P : QPlace → ℕ → Type) (L : Type) [Field L] [CharZero L] where
  atPlace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) (v : QPlace) : P v (Module.finrank ℂ V)
  equivariant {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ (L ≃ₐ[ℚ] L) V} {σ : Representation ℂ (L ≃ₐ[ℚ] L) W}
    (e : Representation.Equiv ρ σ) :
    (⟨_, atPlace ρ⟩ : Packet P) = ⟨_, atPlace σ⟩

section
variable {P : QPlace → ℕ → Type} {O : LocalOperations P}
variable {L : Type} [Field L] [CharZero L]

/-- Transport through a group isomorphism preserves the lattice of invariant subspaces. -/
private def subspaceOrderIso {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (e : H ≃* G) :
    Subrepresentation (ρ.comp e.toMonoidHom) ≃o Subrepresentation ρ where
  toFun K := ⟨K.toSubmodule, fun g x hx => by simpa using K.apply_mem_toSubmodule (e.symm g) hx⟩
  invFun K := ⟨K.toSubmodule, fun g _ hx => K.apply_mem_toSubmodule (e g) hx⟩
  left_inv _ := Subrepresentation.toSubmodule_injective rfl
  right_inv _ := Subrepresentation.toSubmodule_injective rfl
  map_rel_iff' := Iff.rfl

/-- The finite-image bound and the Brauer–Hecke pole formula for every genuine finite-group
representation, stated before any choice of binary lifts. -/
structure ArtinPoleLaw (T : Theory P O) (D : FieldRestriction P L)
    (q : (L ≃ₐ[ℚ] L) ≃* A5) where
  finiteImage (X : ComplexRep) : T.boundedAtGood (D.atPlace (X.rep.comp q.toMonoidHom))
  brauerHecke (X : ComplexRep) :
    60 * T.localPole (D.atPlace (X.rep.comp q.toMonoidHom)) =
      (∑ g : A5, X.rep.character g * X.rep.character g⁻¹).re

/-- The arithmetic identifications supplied in Sections 1–4 of the paper. This premise concerns
finite Galois representations, their traces, and their local restrictions.
It contains no assumption asserting automorphy of an A₅ row. -/
structure BinaryReduction (T : Theory P O) (D : FieldRestriction P L)
    (q : (L ≃ₐ[ℚ] L) ≃* A5) where
  first : BinaryDatum
  companion : BinaryDatum
  rows : Row → ComplexRep
  traces : ∀ i, Realizes (rows i) i
  restrictions : ∀ i, (⟨_, D.atPlace ((rows i).rep.comp q.toMonoidHom)⟩ : Packet P) =
    ⟨degree i, rowParameter O (T.artinAt first) (T.artinAt companion) i⟩

private def packetPole (T : Theory P O) (p : Packet P) : ℝ := T.localPole p.2
private def packetBounded (T : Theory P O) (p : Packet P) : Prop := T.boundedAtGood p.2

private theorem reduced_bounds {T : Theory P O} {D : FieldRestriction P L} {q}
    (A : ArtinPoleLaw T D q) (B : BinaryReduction T D q) (i : Row) :
    T.boundedAtGood (rowParameter O (T.artinAt B.first) (T.artinAt B.companion) i) :=
  (congrArg (packetBounded T) (B.restrictions i)).mp (A.finiteImage (B.rows i))

private theorem reduced_pole {T : Theory P O} {D : FieldRestriction P L} {q}
    (A : ArtinPoleLaw T D q) (B : BinaryReduction T D q) (i : Row) :
    60 * T.localPole (rowParameter O (T.artinAt B.first) (T.artinAt B.companion) i) =
      weighted (character i) (character i) := by
  have hc := congrArg (fun p => 60 * packetPole T p) (B.restrictions i)
  dsimp only [packetPole] at hc
  rw [← hc, A.brauerHecke]
  have tr := B.traces i
  unfold Realizes at tr
  simp only [tr, classOf_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re,
    group_orthogonality, orthogonality]

end

/-- All five irreducibles, for every signature, with equality of parameters at every place.
The hypotheses 'T', 'D', 'A', and 'B' are mathematical inputs in addition to Artin holomorphy. -/
theorem allA5 {P O} (T : Theory P O) (holomorphy : ArtinHolomorphy.Statement)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (q : (L ≃ₐ[ℚ] L) ≃* A5)
    (D : FieldRestriction P L) (A : ArtinPoleLaw T D q) (B : BinaryReduction T D q)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ (L ≃ₐ[ℚ] L) V) [ρ.IsIrreducible] :
    HasReciprocity T ⟨Module.finrank ℂ V, D.atPlace ρ⟩ := by
  let X : ComplexRep := { V := V, rep := ρ.comp q.symm.toMonoidHom }
  have : X.rep.IsIrreducible := (subspaceOrderIso ρ q.symm).isSimpleOrder_iff.mpr inferInstance
  obtain ⟨i, ⟨e⟩⟩ := exhaustive B.rows B.traces X
  have e' : Representation.Equiv ρ ((B.rows i).rep.comp q.toMonoidHom) :=
    Representation.Equiv.mk e.toLinearEquiv fun g => by
      have he := e.toIntertwiningMap.isIntertwining' (q g)
      simpa [X, MonoidHom.comp_apply] using he
  rw [D.equivariant e', B.restrictions i]
  exact reciprocity_from_transfers T holomorphy B.first B.companion (reduced_bounds A B) (reduced_pole A B) i

end Icosahedral
