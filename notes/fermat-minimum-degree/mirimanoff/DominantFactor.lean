import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatDominantFactor

/-- A single dominant degree bounds the weighted sum of the factor heights. -/
theorem discriminant_budget {ι : Type*} (s : Finset ι) (m : ι)
    (hm : m ∈ s) (d h : ι → ℝ) (A p err : ℝ)
    (hA : 0 ≤ A) (hn : ∀ i ∈ s, 0 ≤ d i) (hh : ∀ i ∈ s, 0 ≤ h i)
    (hmx : ∀ i ∈ s, d i ≤ d m)
    (budget : ∑ i ∈ s, d i * h i ≤ p * A + err) :
    (∑ i ∈ s, (2 * d i * (d i * h i) - A * (d i)^2)) ≤
      A * (p^2 - (p - d m)^2) + 2 * d m * err := by
  have term (i : ι) (hi : i ∈ s) :
      2 * d i * (d i * h i) ≤ (2 * d m) * (d i * h i) :=
    mul_le_mul_of_nonneg_right (by linarith only [hmx i hi]) (mul_nonneg (hn i hi) (hh i hi))
  have upper := Finset.sum_le_sum term
  rw [← Finset.mul_sum] at upper
  have mass := mul_le_mul_of_nonneg_left budget (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hn m hm))
  have sq : A * (d m)^2 ≤ ∑ i ∈ s, A * (d i)^2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg hA (sq_nonneg (d i))) hm
  rw [Finset.sum_sub_distrib]
  calc
    _ ≤ (2 * d m) * (p * A + err) - A * (d m)^2 := sub_le_sub (upper.trans mass) sq
    _ = _ := by ring

#print axioms discriminant_budget

/-- If the cost of a second factor exceeds the available discriminant gap,
the largest factor accounts for the entire index set, including multiplicities. -/
theorem only_factor_of_gap {ι : Type*} (s : Finset ι) (m : ι) (hm : m ∈ s)
    (d : ι → ℝ) (p δ : ℝ) (hδ : 0 < δ) (lower : ∀ i ∈ s, δ ≤ d i)
    (total : ∑ i ∈ s, d i ≤ p) (gap : (p - d m)^2 < δ^2) :
    s = {m} := by
  classical
  apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hm)
  intro i hi
  apply Finset.mem_singleton.mpr
  by_contra hne
  have hi' : i ∈ s.erase m := Finset.mem_erase.mpr ⟨hne, hi⟩
  have remd : d i ≤ ∑ j ∈ s.erase m, d j :=
    Finset.single_le_sum (fun j hj => hδ.le.trans (lower j (Finset.mem_of_mem_erase hj))) hi'
  have add := Finset.sum_erase_add s d hm
  have le : δ ≤ p - d m := by linarith only [lower i hi, remd, add, total]
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (by linarith : 0 ≤ p - d m + δ)]

#print axioms only_factor_of_gap
end FermatDominantFactor
