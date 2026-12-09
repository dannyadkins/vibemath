import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace MirimanoffFactorLifting

/-- The numerator of D_m has at most one excess factor at each prime power. -/
theorem one_carry (q a : ℕ) (hq : 2 ≤ q) (ha : a < q) :
    (2*a)%q + a + 2 < 2*q := by
  by_cases h : 2*a < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ 2*a)]
    rw [Nat.mod_eq_of_lt (by omega : 2*a-q < q)]
    omega

/-- The attained indices for the ternary polygon have successive gaps 3^i. -/
theorem ternary_index (i : ℕ) :
    (3^(i+1)-1)/2 = 3^i + (3^i-1)/2 := by
  have hp : 0 < 3^i := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

/-- The coefficients of the divided return are integral at three and tend to zero. -/
theorem divided_return_valuation (j : ℕ) :
    (j+1).factorial.factorization 3 + (j-1)/2 ≤ j := by
  have h := Nat.factorization_factorial_le_div_pred (by decide : Nat.Prime 3) (j+1)
  omega

/-- Cubing a return congruence gains a factor of three even for matrices. -/
theorem cube_precision {A : Type*} [Ring A] (a b z : A) (n : ℕ)
    (h : 3*a-3*b = n • z) :
    (1+3*a)^3-(1+3*b)^3 =
      (n*3) • (z+3*(a*z+z*b+a^2*z+a*z*b+z*b^2)) := by
  let f (d : A) := d+3*(a*d+d*b+a^2*d+a*d*b+d*b^2)
  have identity : (1+3*a)^3-(1+3*b)^3 = 3*f (3*a-3*b) := by
    dsimp [f]
    noncomm_ring
  have linear : f (n • z) = n • f z := by
    dsimp [f]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  rw [identity, h, linear, mul_smul_comm, mul_smul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, f]

variable {R : Type*} [CommRing R]

theorem shift_equation (y j : R) :
    y^3-(2*j+3)*y^2-(6*j-j^2-3)*y-1 =
      y*j^2+(-2*y^2-6*y)*j+(y-1)^3 := by ring

/-- The numerator recurrence for the two roots of the quadratic in J. -/
theorem trace_step (a b u v w : R) (sum : a+b = -v) (prod : a*b = u*w)
    (i : ℕ) : a^(i+2)+b^(i+2) =
      -v*(a^(i+1)+b^(i+1))-u*w*(a^i+b^i) := by
  rw [← sum, ← prod]
  simp only [pow_succ]
  ring

/-- The branch return divided by its exponent has an integral cubic step at three. -/
theorem cubing_return (z : R) : (1+3*z)^3 = 1+9*(z+3*z^2+3*z^3) := by ring

#print axioms divided_return_valuation
#print axioms cube_precision
#print axioms one_carry
#print axioms ternary_index
#print axioms shift_equation
#print axioms trace_step
#print axioms cubing_return

end MirimanoffFactorLifting
