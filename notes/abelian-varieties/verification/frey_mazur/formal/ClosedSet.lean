import frey_mazur.formal.Infinitesimal

set_option autoImplicit false
noncomputable section
namespace Coleman.ClosedSet
open CategoryTheory AlgebraicGeometry TopologicalSpace Scheme.IdealSheafData
variable {X Y : Scheme.{0}} (Z : Closeds X)

abbrev locus : Scheme := (vanishingIdeal Z).subscheme
abbrev inc : locus Z ⟶ X := (vanishingIdeal Z).subschemeι

theorem image : Set.range (inc Z) = (Z : Set X) := by
  rw [inc,range_subschemeι]
  rfl

theorem reduced : IsReduced (locus Z) := by
  rw [IsReduced.iff_of_openCover _ (vanishingIdeal Z).subschemeCover.openCover]
  intro U
  change X.affineOpens at U
  change IsReduced (Spec (.of (Γ(X, U.1) ⧸ (vanishingIdeal Z).ideal U)))
  apply (affine_isReduced_iff _).mpr
  rw [← Ideal.isRadical_iff_quotient_reduced,vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

theorem integral (h : IsIrreducible (Z : Set X)) : IsIntegral (locus Z) := by
  have := reduced Z
  have : IrreducibleSpace (locus Z) := Subtype.irreducibleSpace h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem radical [IsReduced Y] (f : Y ⟶ X) [QuasiCompact f] : f.ker.radical = f.ker := by
  ext U : 2
  rw [radical_ideal,Scheme.Hom.ker_apply]
  apply le_antisymm _ Ideal.le_radical
  rintro x ⟨n,hn⟩
  rw [RingHom.mem_ker,map_pow] at hn
  exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n,hn⟩)

theorem lift [IsReduced Y] (f : Y ⟶ X) [QuasiCompact f] (h : ∀ y, f y ∈ Z) :
    ∃ l : Y ⟶ locus Z, l ≫ inc Z = f := by
  have e : (inc Z).ker ≤ f.ker := by
    rw [inc,ker_subschemeι]
    have sub : f.ker.support ≤ Z := by
      change (f.ker.support : Set X) ⊆ (Z : Set X)
      rw [f.support_ker]
      exact closure_minimal (Set.range_subset_iff.mpr h) Z.isClosed
    have le := vanishingIdeal_antimono sub
    rw [vanishingIdeal_support,radical] at le
    exact le
  exact ⟨_,IsClosedImmersion.lift_fac _ _ e⟩

#print axioms reduced
#print axioms integral
#print axioms lift
end Coleman.ClosedSet
end
