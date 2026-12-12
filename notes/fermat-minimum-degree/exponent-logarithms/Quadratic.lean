import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FermatQuadratic
variable {K : Type*} [Field K]

theorem five (z : K) : z^2+z-1-(z-2)^2 = 5*(z-1) := by ring

theorem seven (z : K) : z^3+z^2-2*z-1-(z-2)^3 = 7*(z-1)^2 := by ring

/-- The norm in the imaginary quadratic subfield. -/
theorem norm (A B p τ : K) (h : τ^2 = -p) :
    (A+B*τ)*(A-B*τ) = A^2+p*B^2 := by linear_combination -B^2*h

/-- Linearization of the numerator and denominator around A. -/
theorem leading (A B t : K) (ha : A ≠ 0) (ht : A-B*t ≠ 0) :
    (A+B*t)/(A-B*t) - 1 - 2*B*t/A = 2*B^2*t^2/(A*(A-B*t)) := by
  field_simp
  ring

/-- Geometric sum after replacing the Teichmüller lift by its residue. -/
theorem geometric (q : K) (f : ℕ) (hf : 1 ≤ f) (h : q^f = 1) :
    q * (∑ _i ∈ Finset.range f, q^(f-1)) = (f : K) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
    ← pow_succ', Nat.sub_add_cancel hf, h, mul_one]

theorem correction (A B f h m d : K) (ha : A ≠ 0)
    (hh : h ≠ 0) (hm : m ≠ 0) (hf : f ≠ 0) :
    -((d/h)*(-(2*B)/(A*f)))/m = 2*d*B/(h*m*A*f) := by
  field_simp

theorem witnesses :
    19^2 + 139*1^2 = 4*5^3 ∧ 11^2 + 139*3^2 = 4*7^3 ∧
    17^2 + 211*1^2 = 4*5^3 ∧ 33^2 + 283*1^2 = 4*7^3 := by decide

#print axioms five
#print axioms seven
#print axioms norm
#print axioms leading
#print axioms geometric
#print axioms correction
#print axioms witnesses
end FermatQuadratic
