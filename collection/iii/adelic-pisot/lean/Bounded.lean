import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! The normalized determinant need only give a bounded index.
The subgroup whose reduction is being tested need not be normal. -/
namespace SmallPoints
open scoped commutatorElement
open Subgroup

/-- h is degree times height, L the log of the collision prime.
The term e includes the contribution of the finite punctures. -/
theorem atMostFour (n : ℕ) (h L e : ℝ)
    (pos : 0 < L) (small : 100*h ≤ 101*L) (cost : 100*e ≤ 2*L)
    (gain : (n:ℝ) * (49*L-100*e) ≤ 200*h) : n ≤ 4 := by
  by_contra! bad
  have hn : (5:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt bad
  have lower := mul_le_mul_of_nonneg_right hn (show 0 ≤ 49*L-100*e by linarith)
  linarith

variable {G B : Type*} [Group G] [Group B] [Finite G]
theorem retain (H F : Subgroup G) (r : G →* B) {p : ℕ} (hp : p.Prime)
    (hi : H.index < p) :
    Subgroup.closure {x : B | x ∈ F.map r ∧ x^p = 1} ≤ (H ⊓ F).map r := by
  rw [Subgroup.closure_le]
  rintro x ⟨⟨g,hg,rfl⟩,ord⟩
  obtain ⟨m,hm,ms,mem⟩ := H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite g
  have co : m.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun d => (ms.trans_lt hi).not_ge (Nat.le_of_dvd hm d))).symm
  have h : m.Coprime (orderOf (r g)) :=
    co.of_dvd_right (orderOf_dvd_of_pow_eq_one ord)
  obtain ⟨k,hk⟩ := exists_pow_eq_self_of_coprime h
  exact ⟨(g^m)^k, (H ⊓ F).pow_mem (show g^m ∈ H ⊓ F from ⟨mem,F.pow_mem hg m⟩) k,
    by rw [map_pow,map_pow,hk]⟩

theorem residual (H F : Subgroup G) (r : G →* B) {p : ℕ} (hp : p.Prime)
    (big : 4 < p) (D : Subgroup B)
    (derived : ⁅F.map r,F.map r⁆ = D)
    (gen : D ≤ Subgroup.closure {x : B | x ∈ F.map r ∧ x^p = 1})
    (perfect : ⁅D,D⁆ = D)
    (h L e : ℝ) (pos : 0 < L) (small : 100*h ≤ 101*L) (cost : 100*e ≤ 2*L)
    (gain : (H.index:ℝ) * (49*L-100*e) ≤ 200*h) :
    (⁅H ⊓ F,H ⊓ F⁆).map r = D := by
  have hD := gen.trans (retain H F r hp ((atMostFour _ h L e pos small cost gain).trans_lt big))
  rw [Subgroup.map_commutator]
  refine le_antisymm ?_ ?_
  · rw [← derived]
    exact Subgroup.commutator_mono (map_mono inf_le_right) (map_mono inf_le_right)
  · exact perfect.ge.trans (Subgroup.commutator_mono hD hD)

#check residual
#print axioms atMostFour
#print axioms retain
#print axioms residual
end SmallPoints
