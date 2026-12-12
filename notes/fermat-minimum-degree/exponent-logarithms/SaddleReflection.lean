import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Polynomial
namespace FermatSaddleReflection

section
variable {K : Type*} [Field K]

/-- Reduction of the derivative condition. This applies to the two
possible odd powers on the large disc and to the linear term after recentering. -/
theorem oddCoeff (h : (2 : K) = 0) {U : K[X]} (hd : derivative U = 0)
    (k : ℕ) : U.coeff (2*k+1) = 0 := by
  have hc := coeff_derivative U (2*k)
  rw [hd, coeff_zero] at hc
  simpa [Nat.cast_mul, h] using hc.symm

theorem noPartner (h : (2 : K) = 0) (a b c : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    derivative (C c*X^2+C a*X^3+C b*X^5 : K[X]) ≠ 0 := by
  intro hd
  rcases hab with ha | hb
  · have z := oddCoeff h hd 1
    exact ha (by simpa [coeff_add, coeff_C_mul, coeff_X_pow] using z)
  · have z := oddCoeff h hd 2
    exact hb (by simpa [coeff_add, coeff_C_mul, coeff_X_pow] using z)

theorem recentered (h : (2 : K) = 0) (c : K) (hc : c ≠ 0) :
    derivative (C c*X^1 : K[X]) ≠ 0 := by
  intro hd
  have z := oddCoeff h hd 0
  exact hc (by simpa [coeff_C_mul, coeff_X_pow] using z)

/-- The step from the linear to the cubic coefficient of the reciprocal cubic. -/
theorem cubic (a b c : K) (hz : a+b+c = 0) (u v : K)
    (hv : v = (a+b+c)*u - (a*b+a*c+b*c)*(a+b+c) + a*b*c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : v ≠ 0 := by
  rw [hv,hz, zero_mul, mul_zero, sub_zero, zero_add]
  exact mul_ne_zero (mul_ne_zero ha hb) hc

/-- Difference of the two fractional linear parameters, with denominators cleared. -/
theorem cross (x y u v m : K) :
    m*(u-x)*(v-y)-m*(v-x)*(u-y) = m*(x-y)*(u-v) := by ring

/-- The two ratios at a distinct partner cannot both have square one. -/
theorem twoSigns (h : (2 : K) ≠ 0) (z x : K) (hz : z ≠ x)
    (ha : z^2 = x^2) (hb : (1-z)^2 = (1-x)^2) : False := by
  have he : 2*(z-x) = 0 := by
    calc
      _ = (z^2-x^2)-((1-z)^2-(1-x)^2) := by ring
      _ = 0 := by rw [ha,hb]; ring
  exact (mul_ne_zero h (sub_ne_zero.mpr hz)) he
end

/-- The uniform radii give a strict contraction and reflection error bound. -/
theorem radii (r ρ s M τ : ℝ) (hr : 0 < r) (hc : 4*r^3 ≤ 1)
    (hp : 0 < ρ) (hs : 0 < s) (hρ : ρ ≤ r) (hsr : s ≤ r)
    (hm : 2 ≤ M) (ht : M*τ = ρ*s) :
    2*ρ < M ∧ 0 < τ ∧ 5*τ < 1 ∧ 8*ρ*τ ≤ 1 := by
  have hm' : 0 < M := by linarith
  have ht' : 0 < τ := pos_of_mul_pos_right (by rw [ht]; positivity : 0 < M*τ) hm'.le
  have hr2 : r^2 < 2/5 := by
    by_contra! h
    have e : (2/5 : ℝ)^3 ≤ (r^2)^3 := by
      exact pow_le_pow_left₀ (by norm_num) h _
    have f : (4*r^3)^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (by positivity) hc _
    nlinarith
  have hrp : ρ*s ≤ r^2 := by
    rw [sq]
    exact mul_le_mul hρ hsr hs.le hr.le
  have ht2 : 2*τ ≤ r^2 := by
    exact le_trans (mul_le_mul_of_nonneg_right hm ht'.le) (ht.le.trans hrp)
  have h8 := mul_le_mul hρ ht2 (by positivity) hr.le
  exact ⟨by nlinarith, ht', by linarith, by nlinarith⟩

/-- The linear Taylor term must lose norm once the two reflection
values agree more closely than the displacement. -/
theorem derivativeLoss (ρ τ δ d A : ℝ) (p : 0 < δ) (q : δ < 1) (t : 0 < τ)
    (hA : A ≤ τ*δ/2) (h : ρ*δ*d ≤ max A (τ*δ^2)) :
    ρ*d < τ := by
  have hmax : max A (τ*δ^2) < τ*δ :=
    max_lt (by nlinarith) (by nlinarith [mul_pos (mul_pos t p) (sub_pos.mpr q)])
  apply lt_of_mul_lt_mul_right _ p.le
  linarith

/-- The triangular contraction, one forward pass at arbitrary index. -/
theorem forward (err : ℕ → ℝ) (κ D : ℝ) (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (h0 : err 0 = 0) (step : ∀ j, err (j+1) ≤ max (err j) (κ*D)) :
    ∀ j, err j ≤ κ*D := by
  intro j
  induction j with
  | zero => rw [h0]; positivity
  | succ j ih => exact (step j).trans (max_le ih le_rfl)

#print axioms noPartner
#print axioms radii
#print axioms derivativeLoss
end FermatSaddleReflection
