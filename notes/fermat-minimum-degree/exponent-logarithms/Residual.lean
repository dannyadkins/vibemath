import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

namespace FermatResidual

/-- Use only the second cusp bound and twice the sixth-root bound. -/
theorem size (p A B C h : ℕ) (hp : 11 ≤ p) (odd : p%2=1)
    (order : B ≤ A) (budget : A+B+C+2*h ≤ p-6) :
    max B (2*h) + 6 < p ∧ A + max B (2*h) + 6 ≤ p := by omega

theorem rows (p A L i : ℕ) (h : L+6 < p) (b : A+L+6 ≤ p)
    (hi : i ≤ L+3) : i+2+(A-1) ≤ p-2 := by omega

/-- Each compressed row uses at most five later entries. -/
theorem extra (L : ℕ) : L+L/2+5 ≤ 3*((L+4)/2) := by omega

/-- A signed integer of size at most B is recovered uniquely from the CRT. -/
theorem unique (a b M B : ℤ) (big : 2*B < M)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B)
    (same : M ∣ a-b) : a=b := by
  obtain ⟨k,h⟩ := same
  rcases lt_trichotomy k 0 with lt|eq|gt
  · have z := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ M by omega)
    rw [mul_neg_one] at z
    omega
  · rw [eq,mul_zero] at h
    omega
  · have z := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ M by omega)
    rw [mul_one] at z
    omega

variable {K : Type*} [Field K]
theorem local_factors (w z : K) (hw : w^2-w+1=0) :
    (2*w-1)^2 = -3 ∧
    (w+(2*w-1)*z)*(1-(w+(2*w-1)*z)) = 1+3*z+3*z^2 ∧
    2*(w+(2*w-1)*z)-1 = (2*w-1)*(1+2*z) ∧
    w+(2*w-1)*z-(1-w) = (2*w-1)*(1+z) := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 4*hw
  · linear_combination -(1+2*z)^2*hw
  · ring
  · ring

/-- The two parity groups separate either pair even after column rescaling. -/
theorem recover (u v a b c : K) (two : (2:K) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (even : a*(u+c*v)=0) (odd : b*(u-c*v)=0) : u=0 ∧ v=0 := by
  have e := (mul_eq_zero.mp even).resolve_left ha
  have o := (mul_eq_zero.mp odd).resolve_left hb
  have h : 2*u=0 := by linear_combination e+o
  have z := (mul_eq_zero.mp h).resolve_left two
  rw [z,zero_add] at e
  exact ⟨z,(mul_eq_zero.mp e).resolve_left hc⟩

#print axioms size
#print axioms rows
#print axioms extra
#print axioms unique
#print axioms local_factors
#print axioms recover
end FermatResidual
