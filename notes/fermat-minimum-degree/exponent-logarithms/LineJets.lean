import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatLineJets
open Finset

variable {K : Type*} [Field K]

/-- Minus 48 times the cubic coefficient of
    (1+t)⁻¹ (log(1+t)/t)^a in falling factorial coordinates. -/
theorem diagonal (a : K) :
    48 + 24*a + (16*a+6*a*(a-1)) + (12*a+8*a*(a-1)+a*(a-1)*(a-2))
      = (a+3)*(a+4)^2 := by ring

/-- Top row of the inverse chart when only degree p-5 survives.
    The equations are indexed by the exponent of the second variable. -/
theorem triangular {p : ℕ} [Fact p.Prime] (v : ℕ → ZMod p)
    (A : ℕ → ℕ → ZMod p)
    (rows : ∀ i, i+5 ≤ p →
      (((p-5-i:ℕ):ZMod p)+3)*(((p-5-i:ℕ):ZMod p)+4)^2 * v i + ∑ j ∈ range i, A i j * v j = 0)
    (i : ℕ) (hi : i+5 ≤ p) : v i = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have nz (j : ℕ) (pos : 0 < j) (lt : j < p) : (j:ZMod p) ≠ 0 := by
      intro eq
      have := congrArg ZMod.val eq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt lt, ZMod.val_zero] at this
      omega
    have h₃ : ((p-5-i:ℕ):ZMod p)+3 ≠ 0 := by
      simpa using nz (p-5-i+3) (by omega) (by omega)
    have h₄ : ((p-5-i:ℕ):ZMod p)+4 ≠ 0 := by
      simpa using nz (p-5-i+4) (by omega) (by omega)
    have eq := rows i hi
    rw [sum_eq_zero (fun j hj => by
      rw [ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega), mul_zero]),
      add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero h₃ (pow_ne_zero 2 h₄))

/-- Coefficients of degree five and seven of the odd action. -/
theorem jacobi (x y : K) :
    x^5+y^5-(x+y)^5 = -5*x*y*(x+y)*(x^2+x*y+y^2) ∧
    x^7+y^7-(x+y)^7 = -7*x*y*(x+y)*(x^2+x*y+y^2)^2 := by
  constructor <;> ring

/-- The diagonal cup term is a coboundary and its quadratic
    correction vanishes on the chosen local functional. -/
theorem coboundary (c x y : K) :
    c*(x+y)^2 - c*x^2 - c*y^2 = 2*c*x*y := by ring

theorem tenth (c a b e m n d z : K) (hc : 2*e = -1)
    (ha : a = 0) (hb : b = 0)
    (localEq : c = z + m*a + e*d + n*b) (globalEq : c = 0) (hz : z = 0) :
    d = 0 := by
  linear_combination d*hc + 2*localEq - 2*globalEq + 2*hz + 2*m*ha + 2*n*hb

/-- The transverse quadratic term in a noncuspidal direction. -/
theorem transverse (a b : K) :
    a*b^2+b*(-a)^2 = a*b*(a+b) := by ring

theorem widths (p : ℕ) (hp : 41 ≤ p) :
    3*6 + 2*11 ≤ (p-2)+1 ∧ 5 ≤ p-7 ∧ 10 ≤ (p-1)/2-3 := by omega

theorem extraDirection (p : ℕ) (hp : 17 ≤ p) : 1 ≤ (p-1)/2-2-5 := by omega

#print axioms diagonal
#print axioms triangular
#print axioms jacobi
#print axioms coboundary
#print axioms tenth
#print axioms transverse
#print axioms widths
#print axioms extraDirection

end FermatLineJets
