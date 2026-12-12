import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FermatNinthComparison

variable {K : Type*} [Field K]

/-- Calibration on one nonzero test fixes the ratio on a line. -/
theorem calibrate {V : Type*} (analytic cyclic : V → K)
    (test x : V) (m : K) (hm : m ≠ 0)
    (ha : analytic test = -(1/m)) (hc : cyclic test = 1)
    (line : ∃ t : K, analytic x = t * analytic test ∧ cyclic x = t * cyclic test) :
    cyclic x = -m * analytic x := by
  obtain ⟨t,h,k⟩ := line
  rw [h,k,ha,hc]
  field_simp

/-- Only a difference of symbols has boundary zero. -/
theorem compare (u δ m h b localVal globalVal : K) (hm : m ≠ 0)
    (hcal : localVal - globalVal = -m *
      (u * δ * (h/m - 1/2) - u*δ*b)) :
    localVal - globalVal = u * δ * (m/2 - h + m*b) := by
  rw [hcal]
  have key : m * (h / m) = h := mul_div_cancel₀ _ hm
  linear_combination -u * δ * key

/-- The component at index k+2 has slope -s. -/
theorem slope (a b d s u C x y z : K) (hd : d ≠ 0)
    (ev : a*x + b*(s*x) + (-s*d)*y + d*z = d*x*u*C) :
    z-s*y = (u*C-(a+s*b)/d)*x := by
  apply mul_left_cancel₀ hd
  have key : d*((a+s*b)/d) = a+s*b := mul_div_cancel₀ _ hd
  linear_combination ev + x * key

/-- Recover the seventh equation using the two normalized reference digits. -/
theorem eliminate (c u C₂ C₄ C₆ s d₄ d₅ a₆ a₇ r₆ r₈ r₉ : K)
    (torsion : d₅-s*d₄ = u*C₂-c)
    (pair : a₇-s*a₆ = u*C₄-c)
    (target : r₉-s*r₈ = (u*C₆-c)*r₆) :
    u*(C₄-C₂) = a₇-s*a₆-d₅+s*d₄ ∧
    r₉-s*r₈ = (a₇-s*a₆+u*(C₆-C₄))*r₆ := by
  constructor
  · linear_combination torsion - pair
  · linear_combination target - r₆ * pair

theorem endpoint (g k i n loss : ℕ)
    (hg : 23 ≤ g) (hk : k ≤ 6) (hi : i ≤ 3)
    (hn : 3 ≤ n) (hl : loss = 0 ∨ (2*g+1 ≤ n ∧ loss ≤ n-1)) :
    2*g-k-3 + loss < n*(g-k-i-1) := by
  have eq : g-k-i-1 + k + i + 1 = g := by omega
  have eq' : 2*g-k-3 + k + 3 = 2*g := by omega
  rcases hl with hl | ⟨hn',hl⟩
  · have h := Nat.mul_le_mul_right (g-k-i-1) hn
    omega
  · have h := Nat.mul_le_mul_left n (show 10 ≤ g-k-i-1 by omega)
    omega

#print axioms calibrate
#print axioms compare
#print axioms slope
#print axioms eliminate
#print axioms endpoint

end FermatNinthComparison
