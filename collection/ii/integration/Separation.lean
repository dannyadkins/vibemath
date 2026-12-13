import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SeparationTest
open Finset

theorem threshold (x v t : ℝ) (ht : 0 < t) (gap : x = 0 ∨ t ≤ |x|)
    (error : |v - x| ≤ t / 4) : x = 0 ↔ |v| < t / 2 := by
  constructor
  · intro hz
    rw [hz, sub_zero] at error
    linarith
  · intro hs
    rcases gap with h | h
    · exact h
    · have hx : |x| ≤ |v| + |v-x| := by
        calc
          _ = |v - (v-x)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith

/-- One coordinate of the simultaneous approximation lattice. -/
theorem residual {I : Type*} [Fintype I] (a u z : I → ℝ) (b : ℝ)
    (err : ∀ i, |b * z i - u i| ≤ 1) :
    |b * (∑ i, a i * z i) - ∑ i, a i * u i| ≤ ∑ i, |a i| := by
  rw [Finset.mul_sum, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => ?_
  rw [show b * (a i * z i) - a i * u i = a i * (b * z i - u i) by ring,
      abs_mul]
  simpa using mul_le_mul_of_nonneg_left (err i) (abs_nonneg (a i))

theorem recover {I : Type*} [Fintype I] (a u z : I → ℝ) (b t : ℝ)
    (hb : 0 < b) (err : ∀ i, |b * z i - u i| ≤ 1)
    (gap : (∑ i, a i * z i) = 0 ∨ t ≤ |∑ i, a i * z i|)
    (small : (∑ i, |a i|) + |∑ i, a i * u i| < b*t) :
    (∑ i, a i * z i) = 0 := by
  rcases gap with h|h
  · exact h
  · have hr := residual a u z b err
    have hp := abs_sub_abs_le_abs_sub (b * ∑ i, a i * z i) (∑ i, a i * u i)
    rw [abs_mul, abs_of_pos hb] at hp
    have hh := mul_le_mul_of_nonneg_left h hb.le
    linarith

/-- Finite descent from the last short orthogonal length. The length
array stores squared lengths in rank order. -/
theorem earlier_length (d : ℕ → ℝ) (step : ∀ i, d i ≤ 2 * d (i+1))
    (i n : ℕ) : d i ≤ 2^n * d (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (step _) (by positivity))

#print axioms threshold
#print axioms residual
#print axioms recover
#print axioms earlier_length
end SeparationTest
