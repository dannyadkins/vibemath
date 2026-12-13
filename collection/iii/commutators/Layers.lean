import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
Positive layers in the full linear calculation, indexed from 0 in the input
(depth 1) and output (depth 2). No monotonicity of input layers, or inclusion
of the first commutator layer in the second, is required.
-/
namespace Uniformity.Levels
open Module Finset

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def cumulative (A : ℕ → Submodule K V) : ℕ → Submodule K V
  | 0 => A 0
  | i+1 => cumulative A i ⊔ A (i+1)

theorem covers (A : ℕ → Submodule K V) (i : ℕ) : A i ≤ cumulative A i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_sup_right

theorem increasing (A : ℕ → Submodule K V) : Monotone (cumulative A) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

theorem cost [FiniteDimensional K V] (A : ℕ → Submodule K V) (n : ℕ) :
    (∑ i ∈ range n, (finrank K V - finrank K (cumulative A i))) ≤
    ∑ i ∈ range n, (finrank K V - finrank K (A i)) := by
  exact sum_le_sum fun i _ => Nat.sub_le_sub_left (Submodule.finrank_mono (covers A i)) _

theorem brackets (A : ℕ → Submodule K V) (B : ℕ → Submodule K W)
    (br : V →ₗ[K] V →ₗ[K] W) (hb : Monotone B)
    (rule : ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, br x y ∈ B (i+j))
    (i j : ℕ) (x : V) (hx : x ∈ cumulative A i)
    (y : V) (hy : y ∈ cumulative A j) : br x y ∈ B (i+j) := by
  have left (r : ℕ) (z : V) (hz : z ∈ A r) :
      ∀ m, ∀ v ∈ cumulative A m, br z v ∈ B (r+m) := by
    intro m
    induction m with
    | zero => exact rule r 0 z hz
    | succ m ih =>
      intro v hv
      rw [cumulative] at hv
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      rw [map_add]
      exact (B _).add_mem (hb (by omega : r+m ≤ r+(m+1)) (ih u hu)) (rule _ _ z hz w hw)
  induction i generalizing x with
  | zero => exact left 0 x hx j y hy
  | succ i ih =>
    rw [cumulative] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply]
    exact (B _).add_mem (hb (by omega : i+j ≤ i+1+j) (ih u hu)) (left _ v hv j y hy)

/-- Summed cost of the three independent output brackets at the pairwise
sums of input depths. The depth-one layer is counted separately in w.
The correction s includes the excess cost of the original layers. -/
theorem pairCost (a b c w s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (input : (a-1)+(b-1)+(c-1) ≤ s)
    (output : w ≤ (a+b-1)+(a+c-1)+(b+c-1)) : w ≤ 2*s+3 := by
  omega

end Uniformity.Levels
#print axioms Uniformity.Levels.covers
#print axioms Uniformity.Levels.increasing
#print axioms Uniformity.Levels.cost
#print axioms Uniformity.Levels.brackets
#print axioms Uniformity.Levels.pairCost
