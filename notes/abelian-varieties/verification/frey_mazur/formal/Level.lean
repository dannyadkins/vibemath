import frey_mazur.formal.Galois
import Mathlib.RingTheory.AlgebraicIndependent.Basic

set_option autoImplicit false
noncomputable section
namespace Coleman.Level
open Module AV AV.Change
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] {A : AV K} {m : ℕ}

/-- Cut out the field by a finite permutation action. -/
theorem extension (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    {P : Type} [Finite P] (a : (Ω ≃ₐ[K] Ω) →* Equiv.Perm P)
    (op : IsOpen (a.ker : Set (Ω ≃ₐ[K] Ω))) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      L.fixingSubgroup = a.ker ∧ finrank K L ≤ (Nat.card P).factorial := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨a.ker,a.ker.isClosed_of_isOpen op⟩
  let L := IntermediateField.fixedField a.ker
  have he : L.fixingSubgroup = a.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have normal : a.ker.Normal := inferInstance
  obtain ⟨dim,gal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [he]; exact ⟨op,normal⟩)
  have : H.Normal := normal
  have e : (L ≃ₐ[K] L) ≃* a.range :=
    (InfiniteGalois.normalAutEquivQuotient H).symm.trans (QuotientGroup.quotientKerEquivRange a)
  let _ : Fintype P := Fintype.ofFinite _
  classical
  refine ⟨L,dim,gal,he,?_⟩
  rw [← IsGalois.card_aut_eq_finrank,Nat.card_congr e.toEquiv]
  refine (Nat.card_le_card_of_injective (fun u : a.range => u.val) Subtype.val_injective).trans ?_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm]

def perm (A : AV K) (m : ℕ) : Gal K →* Equiv.Perm (A.torsion m) where
  toFun σ :=
    { toFun := act σ
      invFun := act σ⁻¹
      left_inv := fun x => Subtype.ext (show action A σ⁻¹ (action A σ x.val) = x.val by
        rw [← act_mul,inv_mul_cancel,act_one])
      right_inv := fun x => Subtype.ext (show action A σ (action A σ⁻¹ x.val) = x.val by
        rw [← act_mul,mul_inv_cancel,act_one]) }
  map_one' := Equiv.ext (fun x => Subtype.ext (act_one x.val))
  map_mul' s t := Equiv.ext (fun x => Subtype.ext (act_mul s t x.val))

theorem perm_open (A : AV K) (m : ℕ) [Finite (A.torsion m)] :
    IsOpen ((perm A m).ker : Set (Gal K)) := by
  have h : ((perm A m).ker : Set (Gal K)) =
      ⋂ x : A.torsion m, {g : Gal K | action A g x.val = x.val} := by
    ext g
    rw [Set.mem_iInter]
    exact ⟨fun hg x => congrArg Subtype.val
      (Equiv.ext_iff.mp ((perm A m).mem_ker.mp hg) x),
      fun hg => (perm A m).mem_ker.mpr (Equiv.ext fun x => Subtype.ext (hg x))⟩
  rw [h]
  exact isOpen_iInter_of_finite fun x => (point_lc x.val).isOpen_fiber _

open IntermediateField

theorem over_empty {Ω : Type} [Field Ω] [CharZero Ω] {σ : ℕ}
    (F : IntermediateField ℚ Ω) [FiniteDimensional ℚ F] (d : finrank ℚ F ≤ σ) :
    ∃ E : IntermediateField (adjoin ℚ (∅ : Set Ω)) Ω,
      Module.rank (adjoin ℚ (∅ : Set Ω)) E ≤ σ ∧ (E : Set Ω) = (F : Set Ω) := by
  rw [IntermediateField.adjoin_empty]
  let H : IntermediateField ℚ Ω := ⊥
  let E := extendScalars (show H ≤ F from bot_le)
  refine ⟨E,?_,rfl⟩
  have h : Module.rank H E ≤ Module.rank ℚ E := rank_top_le_rank_of_isScalarTower ℚ H E
  have f : Module.rank ℚ F ≤ σ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast d
  exact h.trans f

theorem degree {F : Type} [Field F] [NumberField K] [NumberField F] [Algebra K F]
    {d e : ℕ} (a : finrank ℚ K ≤ d) (b : finrank K F ≤ e) :
    finrank ℚ F ≤ d*e := by
  rw [← Module.finrank_mul_finrank ℚ K F]
  exact Nat.mul_le_mul a b

theorem bounded [NumberField K] (A : AV K) (m : ℕ) [Finite (A.torsion m)]
    {d σ : ℕ} (hd : finrank ℚ K ≤ d) (hs : d * (Nat.card (A.torsion m)).factorial ≤ σ) :
    ∃ E : IntermediateField (adjoin ℚ (∅ : Set (AlgebraicClosure K))) (AlgebraicClosure K),
      Module.rank (adjoin ℚ (∅ : Set (AlgebraicClosure K))) E ≤ σ ∧
      ∀ u : AlgebraicClosure K, (∀ g : Gal K, (∀ x : A.torsion m, act g x = x) → g u = u) →
        u ∈ E := by
  obtain ⟨L,fd,gal,he,hL⟩ := extension K (AlgebraicClosure K) (perm A m) (perm_open A m)
  let _ : NumberField L := NumberField.of_module_finite K L
  have f := degree (F := L) hd hL
  let F := L.restrictScalars ℚ
  have : FiniteDimensional ℚ F := inferInstanceAs (FiniteDimensional ℚ L)
  obtain ⟨E,hE,e⟩ := over_empty F (f.trans hs)
  refine ⟨E,hE,fun u hu => ?_⟩
  change u ∈ (E : Set (AlgebraicClosure K))
  rw [e]
  change u ∈ L
  rw [← InfiniteGalois.fixedField_fixingSubgroup L,he]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr (fun g hg => hu g
    (Equiv.ext_iff.mp ((perm A m).mem_ker.mp hg)))

#print axioms bounded

open UniformBombieriLang UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.BirationalTypes MvPolynomial

/-- A degree bound counts the points in each individual field. -/
def Capped {Ω : Type} [Field Ω] [CharZero Ω] {N : ℕ}
    (B : ℕ → ℕ) (X : Set (Fin N → Ω)) : Prop :=
  ∀ s : ℕ, ∀ E : IntermediateField (adjoin ℚ (∅ : Set Ω)) Ω,
    Module.rank (adjoin ℚ (∅ : Set Ω)) E ≤ s →
      (points (E : Set Ω) X).encard ≤ B s

/-- An affine chart, independent of the field where a marking is defined. -/
structure Chart (Ω : Type) [Field Ω] (N σ : ℕ) where
  size : N ≤ σ
  X : Set (Fin N → Ω)
  equations : CutOutInWeight σ X
  general : ∀ (L : Type) [Field L] [Algebra Ω L] (ξ : Fin N → L),
    (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType Ω (adjoin Ω (Set.range ξ))

theorem affine [NumberField K] (A : AV K) (m : ℕ) [Finite (A.torsion m)]
    {d N σ : ℕ} (hd : finrank ℚ K ≤ d) (hs : d * (Nat.card (A.torsion m)).factorial ≤ σ)
    (C : Chart (AlgebraicClosure K) N σ) :
    ∃ D : AffineData (AlgebraicClosure K) N σ, ∀ x ∈ C.X,
      (∀ g : Gal K, (∀ y : A.torsion m, act g y = y) → ∀ j, g (x j) = x j) →
        x ∈ points (D.field : Set (AlgebraicClosure K)) D.X := by
  obtain ⟨E,hE,he⟩ := bounded A m hd hs
  have ind : AlgebraicIndepOn ℚ id (∅ : Set (AlgebraicClosure K)) :=
    algebraicIndependent_empty_type
  refine ⟨⟨C.size,∅,ind,E,hE,C.X,C.equations,C.general⟩,?_⟩
  intro x hx hg
  exact ⟨hx,fun j => he (x j) (fun g h => hg g h j)⟩

#print axioms affine
end Coleman.Level
end
