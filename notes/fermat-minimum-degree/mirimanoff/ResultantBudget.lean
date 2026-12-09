import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MirimanoffResultant

/-- A linear upper bound in the largest weight when each adjusted summand
is nonnegative. Errors may also be used to absorb the negative part. -/
theorem linear_budget {ι : Type*} (s : Finset ι) (w v e : ι → ℝ) (M A : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i ∈ s, w i ≤ M) (hw0 : ∀ i ∈ s, 0 ≤ w i)
    (he : ∀ i ∈ s, 0 ≤ e i) (hv : ∀ i ∈ s, 0 ≤ v i + e i)
    (mass : ∑ i ∈ s, v i ≤ A) :
    ∑ i ∈ s, w i * v i ≤ M * (A + ∑ i ∈ s, e i) := by
  calc
    _ ≤ ∑ i ∈ s, M * (v i + e i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (he i hi)) (hw0 i hi)).trans
        (mul_le_mul_of_nonneg_right (hw i hi) (hv i hi))
    _ = M * ((∑ i ∈ s, v i) + ∑ i ∈ s, e i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add mass (le_refl _)) hM

/-- The archimedean lower bound remains linear in the smaller degree
even when the two degrees are nearly equal. -/
theorem cut_lower {p d h A c : ℝ} (hd : 1 ≤ d) (hp : 2*d ≤ p)
    (hh : c ≤ h) (hA : c ≤ A) :
    (p-d-1)*c ≤ (p-2*d)*h+(d-1)*A := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hh),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hA)]

/-- At a residue pair with y=1+x, simultaneous cancellation of the linear
and doubled quadratic binomial coefficients forces both digits to vanish. -/
theorem two_digits {K : Type*} [Field K] (x y a b : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (h1 : x*a = y*b) (h2 : x*a*(a-1) = y*b*(b-1)) :
    a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · rw [ha, mul_zero] at h1
    exact ⟨ha, (mul_eq_zero.mp h1.symm).resolve_left hy⟩
  · rw [← h1] at h2
    have hab : a = b := sub_left_injective (mul_left_cancel₀ (mul_ne_zero hx ha) h2)
    rw [← hab] at h1
    exact (hxy (mul_right_cancel₀ ha h1)).elim

/-- Two surviving orbits must use exactly half the limiting height
budget each and have equal degrees at the limiting point slope two. -/
theorem balanced_limit {z w a b : ℝ} (hz : 1 < 2*z) (hw : 1 < 2*w)
    (ha : z/2 ≤ (2*z-1)*a) (hb : w/2 ≤ (2*w-1)*b)
    (budget : z*a+w*b ≤ 1) : z = 1 ∧ w = 1 ∧ a = 1/2 ∧ b = 1/2 := by
  have lower (x t : ℝ) (hx : 1 < 2*x) (ht : x/2 ≤ (2*x-1)*t) :
      1/2 ≤ x*t := by
    by_contra! h
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr ht),
      mul_pos (sub_pos.mpr hx) (sub_pos.mpr h), sq_nonneg (x-1)]
  have hza := lower z a hz ha
  have hwb := lower w b hw hb
  have za : z*a = 1/2 := by linarith
  have wb : w*b = 1/2 := by linarith
  have rigid (x t : ℝ) (hx : 1 < 2*x) (ht : x/2 ≤ (2*x-1)*t) (he : x*t = 1/2) :
      x = 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr ht),
      congrArg (fun v : ℝ => (2*x-1)*v) he, sq_nonneg (x-1)]
  obtain rfl := rigid z a hz ha za
  obtain rfl := rigid w b hw hb wb
  exact ⟨rfl, rfl, by linarith, by linarith⟩

#print axioms balanced_limit
#print axioms linear_budget
#print axioms cut_lower
#print axioms two_digits

end MirimanoffResultant
