import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace FermatCoordinates

variable {K : Type*} [Field K]

theorem ratio (z y a : K) (h : z * (1-y) = -y) :
    (1-(1-a)*z)*(1-y) = 1-a*y := by
  linear_combination (a-1)*h

theorem smallest_cusp (p c r : ℕ) (hc : 3*c+2 ≤ p)
    (hr : 1 ≤ r) (h : r ≤ c) :
    (2*(p-1)+2 + (p-1))*r < p*(p-1) := by
  have h₁ : 3*r+2 ≤ p := by omega
  have ha := Nat.mul_le_mul_left r (show 3*p-1 ≤ 3*p by omega)
  have hb := Nat.mul_lt_mul_of_pos_left (show 3*r < p-1 by omega)
    (show 0 < p by omega)
  rw [show 2*(p-1)+2+(p-1) = 3*p-1 by omega, Nat.mul_comm _ r]
  exact ha.trans_lt (by convert hb using 1; ring)

/-- Neither a term carrying a multiple of p in its inertia exponent
nor one already at degree p*e survives the indicated trace. -/
theorem inertia (p r e w m a b : ℕ) (he : 0 < e)
    (hr : r < p) (h : r*w = e*(p-1)) (hm : m+2 < p)
    (ha : p ≤ a) (hab : r ∣ a+b) :
    e*m+e*(p-1) < (a+b)*w ∧ e*m+e*(p-1) < p*e+r*w := by
  have h₁ : 2*r ≤ a+b := by
    obtain ⟨t,ht⟩ := hab
    have h₂ : 2 ≤ t := by
      by_contra! h₃
      have := Nat.mul_le_mul_left r (show t ≤ 1 by omega)
      simp only [mul_one] at this
      omega
    exact ht.symm ▸ (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h₂)
  have h₂ : e*m < r*w := h.symm ▸ Nat.mul_lt_mul_of_pos_left (by omega) he
  have h₃ := Nat.mul_le_mul_right w h₁
  rw [Nat.mul_assoc] at h₃
  have h₄ : e*m < e*p := Nat.mul_lt_mul_of_pos_left (by omega) he
  rw [Nat.mul_comm e p] at h₄
  omega

theorem log_correction (m a b : K) (hm : m ≠ 0) :
    (a + b*(m-1)*a)/m - b*a = (1-b)*a/m := by
  field_simp
  ring

theorem lower_row (m n B d : K) (h : m+n=1) :
    m*B*(1+d)+n*B = B*(1-(n-1)*d) := by
  linear_combination B*(1+d)*h

theorem upper_row (m n B C r : K) (h : m+n=1) :
    m*B+n*B*(1+C/r)=B+n*(B/r)*C := by
  simp only [div_eq_mul_inv]
  linear_combination B*h

/-- Exactness in (50) at the middle group, before passing to equivalence
classes. Subtract a chosen lift from the symbols as well as the wedge. -/
theorem pair_exact {S W : Type*} [AddCommGroup S] [AddCommGroup W]
    (δ : S →+ W) (p : ℕ) (s : S) (w : W) (h : δ s = p • w) :
    (∃ a, δ a = w) ↔ (∃ b a, δ b = 0 ∧ s = b + p • a ∧ w = δ a) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨s - p • a, a, by rw [map_sub, map_nsmul, h, sub_self],
      (sub_add_cancel _ _).symm, rfl⟩
  · rintro ⟨_, a, _, _, rfl⟩
    exact ⟨a, rfl⟩

#print axioms pair_exact
#print axioms ratio
#print axioms smallest_cusp
#print axioms inertia
#print axioms log_correction
#print axioms lower_row
#print axioms upper_row
end FermatCoordinates
