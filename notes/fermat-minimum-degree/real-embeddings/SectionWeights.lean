import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatRealDegrees

/-- On the sample with weight v, the excess exponent in the term of weight w. -/
theorem exponent_difference (M w v : ℤ) :
    (M - w)^2 + 2 * (M - v) * w - ((M - v)^2 + 2 * (M - v) * v) =
      (w - v)^2 := by ring

theorem exponent_separation {M w v : ℤ} (h : w ≠ v) :
    (M - v)^2 + 2 * (M - v) * v + 1 ≤ (M - w)^2 + 2 * (M - v) * w := by
  have hsq : 0 < (w - v)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  have hdiff := exponent_difference M w v
  omega

/-- The sum of all normalized off-diagonal magnitudes stays below one. -/
theorem tails_lt_one {ι : Type*} (s : Finset ι) (a : ι → ℝ) (P B : ℝ)
    (hB : 0 < B) (hsize : (s.card : ℝ) * P < B)
    (hterm : ∀ k ∈ s, a k ≤ P / B) : ∑ k ∈ s, a k < 1 := by
  calc
    ∑ k ∈ s, a k ≤ ∑ _k ∈ s, P / B := Finset.sum_le_sum hterm
    _ = ((s.card : ℝ) * P) / B := by simp [mul_div_assoc]
    _ < 1 := (div_lt_one hB).mpr hsize

/-- A strict lower bound for the real fraction of a divisor holds for some orbit. -/
theorem exists_orbit {ι : Type*} (s : Finset ι) (realCount degree : ι → ℝ)
    (fraction : ℝ) (h : fraction * (∑ i ∈ s, degree i) < ∑ i ∈ s, realCount i) :
    ∃ i ∈ s, fraction * degree i < realCount i := by
  by_contra! hn
  have hsum := Finset.sum_le_sum hn
  rw [← Finset.mul_sum] at hsum
  exact (not_lt_of_ge hsum) h

/-- Newton's fifth-power identity, used in the quintic calibration. -/
theorem fifth_power_sum (a b c : ℚ) :
    a^5 + b^5 + c^5 =
      (a + b + c)^5 - 5 * (a + b + c)^3 * (a*b + b*c + c*a)
      + 5 * (a + b + c) * (a*b + b*c + c*a)^2
      + 5 * (a + b + c)^2 * (a*b*c) - 5 * (a*b + b*c + c*a) * (a*b*c) := by
  ring

#print axioms fifth_power_sum
#print axioms exponent_separation
#print axioms tails_lt_one
#print axioms exists_orbit
end FermatRealDegrees
