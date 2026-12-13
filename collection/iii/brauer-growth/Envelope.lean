import Optimizer
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup

/-! Maximal score on a whole finite torsion module, including mixed levels. -/
set_option autoImplicit false
noncomputable section
namespace Growth.Envelope
open Real
open scoped Pointwise
variable {H A : Type*} [Group H] [Finite H] [AddCommGroup A] [Finite A]
  [DistribMulAction H A]

def translate (g : H) (U : AddSubgroup A) : AddSubgroup A :=
  U.map (DistribMulAction.toAddEquiv A g).toAddMonoidHom

omit [Finite H] [Finite A] in
theorem translate_score (g : H) (t : ℝ) (U : AddSubgroup A) :
    score H t (translate g U) = score H t U := by
  have u : U ≃+ translate g U := (DistribMulAction.toAddEquiv A g).addSubgroupMap U
  have h : g • (U : Set A) = (translate g U : Set A) := rfl
  have e : stab H U ≃* stab H (translate g U) :=
    SubMulAction.fixingSubgroupEquivFixingSubgroup h
  unfold score
  rw [Nat.card_congr u.symm.toEquiv, Nat.card_congr e.symm.toEquiv]

/-- At a finite level the group algebra acts by integral linear combinations. -/
def stable (H : Type*) [Group H] [DistribMulAction H A] (U : AddSubgroup A) : Prop :=
  ∀ (g : H) (x : A), x ∈ U → g • x ∈ U

omit [Finite H] [Finite A] in
theorem stable_sum {U : AddSubgroup A} (h : stable H U) (x : A) (hx : x ∈ U)
    {I : Type*} (s : Finset I) (c : I → ℤ) (g : I → H) :
    ∑ i ∈ s, c i • (g i • x) ∈ U :=
  U.sum_mem (fun _ _ => U.zsmul_mem (h _ _ hx) _)

def gain (H : Type*) [Group H] [Finite H] [DistribMulAction H A]
    (t : ℝ) (U : AddSubgroup A) := log (Nat.card U) - t * log (stab H U).index

omit [Finite A] in
theorem gain_eq (H : Type*) [Group H] [Finite H] [DistribMulAction H A]
    (t : ℝ) (U : AddSubgroup A) :
    gain H t U = score H t U - t * log (Nat.card H) := by
  have h := (stab H U).index_mul_card
  have i : 0 < (stab H U).index := (stab H U).index_pos
  have c : (0 : ℝ) < Nat.card (stab H U) := by exact_mod_cast Nat.card_pos
  have j : (0 : ℝ) < (stab H U).index := by exact_mod_cast i
  unfold gain score
  rw [← h,Nat.cast_mul, Real.log_mul j.ne' c.ne']
  ring

theorem reduction (H : Type*) [Group H] [Finite H] [DistribMulAction H A]
    {t : ℝ} (ht : 0 ≤ t) (U : AddSubgroup A) :
    ∃ V : AddSubgroup A, stable H V ∧ gain H t U ≤ gain H t V := by
  let _ : Finite (AddSubgroup A) := Finite.of_injective (fun U : AddSubgroup A => (U : Set A))
    (fun _ _ e => SetLike.coe_injective e)
  obtain ⟨V,maximum,closed⟩ := invariant_optimizer (score H (A := A) t) (inequality H ht)
  refine ⟨V,?_,by rw [gain_eq,gain_eq]; exact sub_le_sub (maximum U) le_rfl⟩
  intro g x hx
  exact closed (translate g) (translate_score g t) ⟨x,hx,rfl⟩


/-- Reduction at any level. It suffices to bound the gain on subgroups preserved
by the integral span of the image, including when that span has bad reduction. -/
theorem test (H : Type*) [Group H] [Finite H] [DistribMulAction H A]
    {t B : ℝ} (ht : 0 ≤ t)
    (bounds : ∀ V : AddSubgroup A,
      (∀ (x : A), x ∈ V → ∀ (s : Finset H) (c : H → ℤ), ∑ g ∈ s, c g • (g • x) ∈ V) →
      log (Nat.card V) ≤ t * log (stab H V).index + B) (U : AddSubgroup A) :
    log (Nat.card U) ≤ t * log (stab H U).index + B := by
  obtain ⟨V,hv,le⟩ := reduction H ht U
  have b := bounds V (fun x hx s c => stable_sum hv x hx s c id)
  unfold gain at le
  linarith only [le,b]


/- Equivariant changes of coordinates preserve the pointwise stabilizer itself. -/
omit [Finite H] [Finite A] in
theorem central_score (H : Type*) [Group H] [DistribMulAction H A]
    (e : A ≃+ A) (he : ∀ g : H, ∀ x, e (g • x) = g • e x)
    (t : ℝ) (U : AddSubgroup A) :
    score H t (U.map e.toAddMonoidHom) = score H t U := by
  have f : stab H (U.map e.toAddMonoidHom) = stab H U := by
    ext g
    unfold stab
    rw [mem_fixingSubgroup_iff,mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      exact e.injective ((he g x).trans (h (e x) ⟨x,hx,rfl⟩))
    · rintro h _ ⟨x,hx,rfl⟩
      exact (he g x).symm.trans (congrArg e (h x hx))
  unfold score
  have h : U ≃+ U.map e.toAddMonoidHom := e.addSubgroupMap U
  rw [f,Nat.card_congr h.symm.toEquiv]

/-- One maximizer is stable under the image and all its commuting automorphisms.
The same V handles both families, including at composite exponent. -/
theorem central_reduction (H : Type*) [Group H] [Finite H] [DistribMulAction H A]
    {t : ℝ} (ht : 0 ≤ t) (U : AddSubgroup A) :
    ∃ V : AddSubgroup A, stable H V ∧
      (∀ e : A ≃+ A, (∀ g : H, ∀ x, e (g • x) = g • e x) → ∀ x ∈ V, e x ∈ V) ∧
      gain H t U ≤ gain H t V := by
  let _ : Finite (AddSubgroup A) := Finite.of_injective (fun U : AddSubgroup A => (U : Set A))
    (fun _ _ e => SetLike.coe_injective e)
  obtain ⟨V,maximum,closed⟩ := invariant_optimizer (score H (A := A) t) (inequality H ht)
  refine ⟨V,?_,?_,by rw [gain_eq,gain_eq]; exact sub_le_sub (maximum U) le_rfl⟩
  · intro g x hx
    exact closed (translate g) (translate_score g t) ⟨x,hx,rfl⟩
  · intro e he x hx
    exact closed (fun W => W.map e.toAddMonoidHom) (central_score H e he t) ⟨x,hx,rfl⟩

/-- Lemma 2. The objective charges the logarithm of the pointwise
stabilizer index. The unique largest maximizer is invariant under H
and under every additive automorphism commuting with H. -/
theorem largest_maximizer (H A : Type*) [Group H] [Finite H]
    [AddCommGroup A] [Finite A] [DistribMulAction H A] {t : ℝ} (ht : 0 ≤ t) :
    ∃! V : AddSubgroup A,
      (∀ U : AddSubgroup A, gain H t U ≤ gain H t V) ∧
      (∀ U : AddSubgroup A, gain H t U = gain H t V → U ≤ V) ∧
      stable H V ∧
      (∀ e : A ≃+ A, (∀ g : H, ∀ x, e (g • x) = g • e x) → ∀ x ∈ V, e x ∈ V) := by
  classical
  let _ : Finite (AddSubgroup A) := Finite.of_injective (fun U : AddSubgroup A => (U : Set A))
    (fun _ _ e => SetLike.coe_injective e)
  obtain ⟨V,maximum,closed⟩ := invariant_optimizer (score H (A := A) t) (inequality H ht)
  have hm : ∀ U : AddSubgroup A, gain H t U ≤ gain H t V := by
    intro U
    rw [gain_eq,gain_eq]
    exact sub_le_sub (maximum U) le_rfl
  have hg : ∀ U : AddSubgroup A, gain H t U = gain H t V → U ≤ V := by
    intro U he
    rw [gain_eq,gain_eq] at he
    have hs : score H t U = score H t V := by linarith only [he]
    let f : AddSubgroup A → AddSubgroup A := fun W => if W = V then U else W
    have hf : ∀ W, score H t (f W) = score H t W := by
      intro W
      by_cases hW : W = V
      · simp [f, hW, hs]
      · simp [f, hW]
    simpa [f] using closed f hf
  refine ⟨V, ⟨hm,hg,?_,?_⟩, ?_⟩
  · intro g x hx
    exact closed (translate g) (translate_score g t) ⟨x,hx,rfl⟩
  · intro e he x hx
    exact closed (fun W => W.map e.toAddMonoidHom) (central_score H e he t) ⟨x,hx,rfl⟩
  · intro W hw
    have e := le_antisymm (hm W) (hw.1 V)
    exact le_antisymm (hg W e) (hw.2.1 V e.symm)

#check largest_maximizer
#print axioms largest_maximizer
#print axioms gain_eq
#check central_reduction
#print axioms central_score
#print axioms central_reduction
#print stable
#print gain
#print axioms translate_score
#print axioms stable_sum
#print axioms reduction
#check test
#print axioms test
end Growth.Envelope
end
