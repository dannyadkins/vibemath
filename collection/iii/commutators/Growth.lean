import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Insert a non-nested residual term in a filtration, conserving total dimension
and the commutator inclusions. We allow completely general bilinear maps. -/
namespace Uniformity.Growth
open Module Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (E : Submodule K V) (U W : ℕ → Submodule K V)

def insertLayer (i : ℕ) : Submodule K V := U i ⊔ (E ⊓ U (i+1))

theorem monotone_insert (hu : Monotone U) : Monotone (insertLayer E U) := by
  intro i j hij
  exact sup_le_sup (hu hij) (inf_le_inf_left E (hu (Nat.succ_le_succ hij)))

theorem insertion_step [FiniteDimensional K V] (hu : Monotone U) (i : ℕ) :
    finrank K (insertLayer E U i) + finrank K (E ⊓ U i : Submodule K V) =
      finrank K (U i) + finrank K (E ⊓ U (i+1) : Submodule K V) := by
  have eq : U i ⊓ (E ⊓ U (i+1)) = E ⊓ U i := by
    rw [← inf_assoc, inf_of_le_left (le_trans inf_le_left (hu (Nat.le_succ i))), inf_comm]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U i) (E ⊓ U (i+1))
  rw [eq] at h
  exact h

theorem insertion_sum [FiniteDimensional K V] (hu : Monotone U)
    (h0 : U 0 = ⊥) (n : ℕ) :
    (∑ i ∈ range n, finrank K (insertLayer E U i)) =
      (∑ i ∈ range n, finrank K (U i)) + finrank K (E ⊓ U n : Submodule K V) := by
  induction n with
  | zero =>
    have eq : E ⊓ U 0 = ⊥ := by rw [h0, inf_bot_eq]
    rw [eq]
    simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    have h := insertion_step E U hu n
    omega

theorem completed_sum [FiniteDimensional K V] (hu : Monotone U)
    (h0 : U 0 = ⊥) {n : ℕ} (hn : U n = ⊤) :
    (∑ i ∈ range n, finrank K (insertLayer E U i)) =
      (∑ i ∈ range n, finrank K (U i)) + finrank K E := by
  have eq : E ⊓ U n = E := by rw [hn, inf_top_eq]
  have h := insertion_sum E U hu h0 n
  rw [eq] at h
  exact h

theorem brackets_insert (b : V →ₗ[K] V →ₗ[K] V) (hw : Monotone W)
    (huu : ∀ i j, ∀ x ∈ U i, ∀ y ∈ U j, b x y ∈ W (i+j))
    (hue : ∀ i, ∀ x ∈ U i, ∀ y ∈ E, b x y ∈ W i)
    (heu : ∀ j, ∀ x ∈ E, ∀ y ∈ U j, b x y ∈ W j)
    (hee : ∀ x ∈ E, ∀ y ∈ E, b x y ∈ W 0)
    (i j : ℕ) (x : V) (hx : x ∈ insertLayer E U i)
    (y : V) (hy : y ∈ insertLayer E U j) : b x y ∈ W (i+j) := by
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨d,hd,f,hf,rfl⟩ := Submodule.mem_sup.mp hy
  simp only [map_add, LinearMap.add_apply]
  exact (W _).add_mem
    ((W _).add_mem (huu i j a ha d hd)
      (hw (Nat.le_add_left j i) (heu j c hc.1 d hd)))
    ((W _).add_mem (hw (Nat.le_add_right i j) (hue i a ha f hf.1))
      (hw (Nat.zero_le _) (hee c hc.1 f hf.1)))

#print axioms monotone_insert
#print axioms insertion_step
#print axioms insertion_sum
#print axioms completed_sum
#print axioms brackets_insert
end Uniformity.Growth
