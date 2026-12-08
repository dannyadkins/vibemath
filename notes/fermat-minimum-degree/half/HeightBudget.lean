import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FermatHeightBudget

/-- The loss from a degree ratio different from one half is a square. -/
private theorem slot_identity (r H : ℝ) :
    2 * (4 * r - 1) * (r * H - 1 / 2) =
      2 * r * ((4 * r - 1) * H - 2 * r) + (2 * r - 1)^2 := by ring

/-- One orbit consumes at least half of the available height. -/
theorem slot_cost {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    (habc : H ≤ 2 * r * (2 * H - 1)) : 1 / 2 ≤ r * H := by
  have hslack : 0 ≤ (4 * r - 1) * H - 2 * r := by linarith only [habc]
  have hden : 0 < 4 * r - 1 := by
    by_contra! hz
    linarith [mul_nonpos_of_nonpos_of_nonneg hz hH]
  have hprod : 0 ≤ 2 * (4 * r - 1) * (r * H - 1 / 2) := by
    rw [slot_identity]
    exact add_nonneg (mul_nonneg (by positivity) hslack) (sq_nonneg _)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * (4 * r - 1))).mp hprod)

/-- Attaining the half-height budget forces an equal degree split. -/
theorem equality_degree {r H : ℝ} (hr : 0 < r)
    (habc : H ≤ 2 * r * (2 * H - 1)) (heq : r * H = 1 / 2) : r = 1 / 2 := by
  have hslack : 0 ≤ (4 * r - 1) * H - 2 * r := by linarith only [habc]
  have hid := slot_identity r H
  rw [heq, sub_self, mul_zero] at hid
  nlinarith [mul_nonneg (show 0 ≤ 2 * r by positivity) hslack, sq_nonneg (2 * r - 1)]

/-- The normalized budget can support at most two orbits, including multiplicity. -/
theorem at_most_two {n : ℕ} (r H : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hH : ∀ i, 0 ≤ H i) (habc : ∀ i, H i ≤ 2 * r i * (2 * H i - 1))
    (hbudget : ∑ i, r i * H i ≤ 1) : n ≤ 2 := by
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => slot_cost (hr i) (hH i) (habc i))
  simp at ht
  have hn : (n : ℝ) ≤ 2 := by linarith
  exact_mod_cast hn

#print axioms slot_cost
#print axioms equality_degree
#print axioms at_most_two

end FermatHeightBudget
