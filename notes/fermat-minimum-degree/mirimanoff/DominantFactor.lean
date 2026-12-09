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

/-- Each field has nonnegative log discriminant. Keeping this sign before
summing the individual determinant bounds charges the total degree away from
a largest orbit linearly. All quantities are normalized to total degree one.
The input error is in the individual brackets, after division by orbit share. -/
theorem complementary_degree_budget {ι : Type*} (s : Finset ι) (m : ι)
    (hm : m ∈ s) (x t D err : ι → ℝ) (τ : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hmax : ∀ i ∈ s, x i ≤ x m)
    (hD : ∀ i ∈ s, 0 ≤ D i)
    (det : ∀ i ∈ s, D i ≤ x i * (2 * t i - x i + err i))
    (mass : ∑ i ∈ s, x i ≤ 1)
    (budget : 2 * (∑ i ∈ s, t i) + (∑ i ∈ s, err i) ≤ 2 + τ) :
    (∑ i ∈ s, D i) + ((∑ i ∈ s, x i) - x m) ≤ 1 + x m * τ := by
  have hxm := (hx m hm).le
  have hxm1 : x m ≤ 1 :=
    (Finset.single_le_sum (fun i hi => (hx i hi).le) hm).trans mass
  have term (i : ι) (hi : i ∈ s) :
      D i ≤ x m * (2 * t i - x i + err i) := by
    have nonneg := nonneg_of_mul_nonneg_right ((hD i hi).trans (det i hi)) (hx i hi)
    exact (det i hi).trans (mul_le_mul_of_nonneg_right (hmax i hi) nonneg)
  have total := Finset.sum_le_sum term
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at total
  have brackets : 2 * (∑ i ∈ s, t i) - (∑ i ∈ s, x i) + (∑ i ∈ s, err i)
      ≤ 2 + τ - (∑ i ∈ s, x i) := by linarith only [budget]
  have bound := total.trans (mul_le_mul_of_nonneg_left brackets hxm)
  nlinarith only [bound, mul_nonneg (sub_nonneg.mpr hxm1) (sub_nonneg.mpr mass)]

#print axioms complementary_degree_budget

/-- The determinant bound and a lower bound linear in the orbit's height
force the orbit to consume at least that fraction of the height budget. -/
theorem orbit_height_share {x t D a : ℝ} (ht : 0 < t)
    (lower : a * t ≤ D) (upper : D ≤ x * (2 * t - x)) : a ≤ t := by
  have h : a * t ≤ t * t := by nlinarith only [lower, upper, sq_nonneg (t - x)]
  exact le_of_mul_le_mul_right h ht

/-- Removing one orbit leaves at most the square of the remaining height
budget as discriminant. The bound is attained by two shares a and 1-a. -/
theorem split_discriminant_budget {ι : Type*} (s : Finset ι) (i : ι)
    (hi : i ∈ s) (t D : ι → ℝ) (a : ℝ)
    (hn : ∀ j ∈ s, 0 ≤ t j) (upper : ∀ j ∈ s, D j ≤ (t j)^2)
    (total : ∑ j ∈ s, t j ≤ 1) (small : a ≤ t i) (other : t i ≤ 1 - a) :
    (∑ j ∈ s, D j) ≤ (1-a)^2 + a^2 := by
  classical
  have rem_nonneg (j : ι) (hj : j ∈ s.erase i) := hn j (Finset.mem_of_mem_erase hj)
  have ht := Finset.sum_erase_add s t hi
  have hrem : ∑ j ∈ s.erase i, t j ≤ 1 - t i := by linarith only [ht, total]
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg rem_nonneg
  have hs := sq_le_sq' (by linarith [Finset.sum_nonneg rem_nonneg]) hrem
  have hsep := Finset.sum_erase_add s (fun j => (t j)^2) hi
  have hcross := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr other)
  exact (Finset.sum_le_sum upper).trans (by nlinarith only [hsq, hs, hsep, hcross])

#print axioms orbit_height_share
#print axioms split_discriminant_budget
end FermatDominantFactor
