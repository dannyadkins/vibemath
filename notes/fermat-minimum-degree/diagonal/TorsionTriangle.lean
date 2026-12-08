import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace DiagonalFermat

/-- The integral trace of the root of unity on the side of length b.
The trace is at most two. Ordering the three lengths then forces either
an equilateral triangle or the additive relation. -/
theorem coefficient_shape {a b c : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (k : ℤ) (hk : k ≤ 2)
    (trace_eq : b^2 + c^2 - a^2 = (k : ℚ) * b * c) :
    (a = b ∧ b = c) ∨ a + b = c := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  by_cases htwo : k = 2
  · right
    subst k
    norm_num at trace_eq
    have h : (c - b - a) * (c - b + a) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h <;> linarith
  · left
    have hk1 : k ≤ 1 := by omega
    have hkR : (k : ℚ) ≤ 1 := by exact_mod_cast hk1
    have hu := mul_le_mul_of_nonneg_right hkR (le_of_lt (mul_pos hb hc))
    have h₁ := mul_nonneg (sub_nonneg.mpr hab) (le_of_lt (add_pos hb ha))
    have h₂ := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hbc)
    have hzero₁ : (b - a) * (b + a) = 0 := by nlinarith
    have hzero₂ : c * (c - b) = 0 := by nlinarith
    constructor
    · rcases mul_eq_zero.mp hzero₁ with h | h <;> linarith
    · rcases mul_eq_zero.mp hzero₂ with h | h <;> linarith

/-- The linear term on the tangent through (1,1) cancels. -/
theorem tangent_linear (a b : ℚ) : a*b + b*(-a) = 0 := by ring

/-- The s² coefficient, apart from the factor p choose 2. -/
theorem tangent_quadratic (a b : ℚ) : a*b^2 + b*(-a)^2 = a*b*(a+b) := by ring

#print axioms coefficient_shape
#print axioms tangent_linear
#print axioms tangent_quadratic
end DiagonalFermat
