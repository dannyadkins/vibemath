import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Real
namespace Growth
variable {H A : Type*} [Group H] [Finite H] [AddCommGroup A] [Finite A]
  [DistribMulAction H A]

/-- Pointwise stabilizers. The full group is allowed to be nonabelian. -/
abbrev stab (H : Type*) [Group H] [DistribMulAction H A] (U : AddSubgroup A) :=
  fixingSubgroup H (U : Set A)

omit [Finite A] in
theorem additive_count (U V : AddSubgroup A) :
    Nat.card U * Nat.card V = Nat.card ↥(U ⊓ V) * Nat.card ↥(U ⊔ V) := by
  have h := U.relIndex_mul_card (U ⊔ V)
  rw [inf_of_le_left le_sup_left, AddSubgroup.relIndex_sup_left] at h
  rw [← h, ← U.relIndex_mul_card V]
  ac_rfl

theorem group_count (U V : Subgroup H) :
    Nat.card U * Nat.card V ≤ Nat.card ↥(U ⊓ V) * Nat.card ↥(U ⊔ V) := by
  have h := U.relIndex_mul_card (U ⊔ V)
  rw [inf_of_le_left le_sup_left] at h
  have t : U.relIndex V ≤ U.relIndex (U ⊔ V) :=
    Subgroup.relIndex_le_of_le_right le_sup_right (by
      intro hz
      rw [hz,zero_mul] at h
      exact Nat.card_pos.ne h)
  rw [← h, ← U.relIndex_mul_card V]
  calc
    _ = Nat.card ↥(U ⊓ V) * (U.relIndex V * Nat.card U) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)

variable (H) in
omit [Finite A] in
theorem stabilizer_count (U V : AddSubgroup A) :
    Nat.card (stab H U) * Nat.card (stab H V) ≤
    Nat.card (stab H (U ⊔ V)) * Nat.card (stab H (U ⊓ V)) := by
  have eq : stab H (U ⊔ V) = stab H U ⊓ stab H V := by
    refine le_antisymm (le_inf (fixingSubgroup_antitone H A
      (show (U : Set A) ⊆ ↑(U ⊔ V) from (show U ≤ U ⊔ V from le_sup_left)))
      (fixingSubgroup_antitone H A (show (V : Set A) ⊆ ↑(U ⊔ V) from (show V ≤ U ⊔ V from le_sup_right)))) ?_
    intro g hg
    apply (mem_fixingSubgroup_iff H).mpr
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [smul_add, (mem_fixingSubgroup_iff H).mp hg.1 y hy, (mem_fixingSubgroup_iff H).mp hg.2 z hz]
  have sub : stab H U ⊔ stab H V ≤ stab H (U ⊓ V) := by
    exact sup_le (fixingSubgroup_antitone H A (fun _ h => h.1))
      (fixingSubgroup_antitone H A (fun _ h => h.2))
  rw [eq]
  exact (group_count _ _).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective
    (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)))

variable (H) in
noncomputable def score (t : ℝ) (U : AddSubgroup A) : ℝ :=
  log (Nat.card U) + t * log (Nat.card (stab H U))

variable (H) in
theorem inequality {t : ℝ} (ht : 0 ≤ t) (U V : AddSubgroup A) :
    score H t U + score H t V ≤ score H t (U ⊔ V) + score H t (U ⊓ V) := by
  have lg (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      log ((a*b : ℕ) : ℝ) = log a + log b := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  have e := congrArg (fun n : ℕ => log (n:ℝ)) (additive_count U V)
  have h := Real.log_le_log (show (0 : ℝ) < ↑(Nat.card (stab H U) * Nat.card (stab H V)) by
      exact_mod_cast Nat.mul_pos Nat.card_pos Nat.card_pos)
    (Nat.cast_le.mpr (stabilizer_count H U V))
  rw [lg _ _ Nat.card_pos Nat.card_pos, lg _ _ Nat.card_pos Nat.card_pos] at e h
  unfold score
  linarith only [e, mul_le_mul_of_nonneg_left h ht]

/-- Every score-preserving map sends the largest maximizer into itself. -/
theorem invariant_optimizer {X : Type*} [Lattice X] [Finite X] [Nonempty X]
    (f : X → ℝ) (h : ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)) :
    ∃ a, (∀ b, f b ≤ f a) ∧ ∀ φ : X → X, (∀ b, f (φ b) = f b) → φ a ≤ a := by
  classical
  obtain ⟨x, -, hx⟩ := Set.exists_max_image Set.univ f (Set.finite_univ) Set.univ_nonempty
  let Z := {z | f z = f x}
  have ne : Z.Nonempty := ⟨x,rfl⟩
  obtain ⟨a, ha, hh⟩ := Set.exists_max_image Z (fun u => (Set.Iic u).ncard)
    (Set.toFinite Z) ne
  change f a = f x at ha
  refine ⟨a, fun b => ha.symm ▸ hx b (Set.mem_univ _), ?_⟩
  intro φ hφ
  have he : f (a ⊔ φ a) = f x := by
    linarith only [h a (φ a), hx (a ⊓ φ a) (Set.mem_univ _),
      hx (a ⊔ φ a) (Set.mem_univ _), hφ a, ha]
  have hle := hh _ he
  by_contra hnot
  have hlt : a < a ⊔ φ a := lt_of_le_not_ge le_sup_left (fun h' => hnot (le_sup_right.trans h'))
  exact (not_lt_of_ge hle) (Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.mpr hlt) (Set.toFinite _))

#print axioms additive_count
#print axioms group_count
#print axioms stabilizer_count
#print axioms inequality
#print axioms invariant_optimizer
end Growth
