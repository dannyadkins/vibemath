import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
Constants of a tuple from its polynomial relations. In the application
A is the algebraic closure of the ground field K, x is the tuple of
entries and W is A(x). Thus W is Galois over K(x). No assumption on
the transcendence degree of the tuple occurs in this calculation.
-/
namespace PeriodDecision
open MvPolynomial

variable {K A W ι : Type*} [Field K] [Field A] [Field W]
    [Algebra K A] [Algebra K W] [Algebra A W] [IsScalarTower K A W]
    (x : ι → W)

/-- An automorphism acts on coefficients alone, leaving all variables fixed. -/
def PreservesRelations (σ : A ≃ₐ[K] A) : Prop :=
  ∀ p : MvPolynomial ι A,
    eval₂Hom (algebraMap A W) x p = 0 ↔
    eval₂Hom ((algebraMap A W).comp σ.toRingEquiv.toRingHom) x p = 0

theorem fixesConstant (z : A) (hz : algebraMap A W z ∈
    IntermediateField.adjoin K (Set.range x)) (σ : A ≃ₐ[K] A)
    (hσ : PreservesRelations x σ) : σ z = z := by
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_range_iff K x _).mp hz
  by_cases hq : aeval x q = 0
  · rw [hq,div_zero] at h
    have e : z = 0 := (algebraMap A W).injective (by rw [h,map_zero])
    rw [e,map_zero]
  let f := algebraMap A W
  let g := (algebraMap A W).comp σ.toRingEquiv.toRingHom
  have e₁ : f.comp (algebraMap K A) = algebraMap K W :=
    (IsScalarTower.algebraMap_eq K A W).symm
  have e₂ : g.comp (algebraMap K A) = algebraMap K W := by
    ext t
    change algebraMap A W (σ (algebraMap K A t)) = _
    rw [σ.commutes,← IsScalarTower.algebraMap_apply]
  let t := C z * MvPolynomial.map (algebraMap K A) q - MvPolynomial.map (algebraMap K A) p
  have rel : eval₂Hom f x t = 0 := by
    unfold t
    rw [map_sub,map_mul,eval₂Hom_C,eval₂Hom_map_hom,eval₂Hom_map_hom,e₁]
    exact sub_eq_zero.mpr ((eq_div_iff hq).mp h)
  have rel' : eval₂Hom g x t = 0 := (hσ t).mp rel
  unfold t at rel'
  rw [map_sub,map_mul,eval₂Hom_C,eval₂Hom_map_hom,eval₂Hom_map_hom,e₂] at rel'
  apply (algebraMap A W).injective
  rw [h]
  exact (eq_div_iff hq).mpr (sub_eq_zero.mp rel')

theorem respectsOfFixing [Normal K A] (σ : W ≃ₐ[K] W)
    (fixed : ∀ i, σ (x i) = x i) :
    PreservesRelations x (σ.restrictNormal A) := by
  have coeff : (algebraMap A W).comp (σ.restrictNormal A).toRingEquiv.toRingHom =
      σ.toRingEquiv.toRingHom.comp (algebraMap A W) := by
    ext a
    exact σ.restrictNormal_commutes A a
  intro p
  rw [coeff]
  have val := eval₂_comp_left σ.toRingEquiv.toRingHom (algebraMap A W) x p
  have same : σ.toRingEquiv.toRingHom ∘ x = x := funext fixed
  rw [same] at val
  change eval₂ (algebraMap A W) x p = 0 ↔ eval₂ _ x p = 0
  rw [← val]
  exact (map_eq_zero_iff _ σ.injective).symm

theorem constants [Normal K A]
    [IsGalois (IntermediateField.adjoin K (Set.range x)) W] (z : A) :
    algebraMap A W z ∈ IntermediateField.adjoin K (Set.range x) ↔
    ∀ σ : A ≃ₐ[K] A, PreservesRelations x σ → σ z = z := by
  refine ⟨fixesConstant x z,fun fixed => ?_⟩
  let L := IntermediateField.adjoin K (Set.range x)
  have h : algebraMap A W z ∈ Set.range (algebraMap L W) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    let τ : W ≃ₐ[K] W := σ.restrictScalars K
    have fix (i : ι) : τ (x i) = x i :=
      σ.commutes (⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩ : L)
    have e := fixed (τ.restrictNormal A) (respectsOfFixing x τ fix)
    change τ (algebraMap A W z) = _
    rw [← τ.restrictNormal_commutes A z,e]
  obtain ⟨b,hb⟩ := h
  rw [← hb]
  exact b.property

#print axioms fixesConstant
#print axioms respectsOfFixing
#print axioms constants
end PeriodDecision
