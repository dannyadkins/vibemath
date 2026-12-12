import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FermatTripleRoots

variable {F : Type*} [Field F]

def root (a b : F) := -(a^2+b^2)/(a*b)

theorem vanishes {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    a^2+root a b*a*b+b^2=0 := by
  unfold root
  field_simp
  ring

theorem triple {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (root a b)^2 + (root b c)^2 + (root c a)^2 +
      root a b * root b c * root c a = 4 := by
  unfold root
  field_simp
  ring

/-- The test uses H(Z) reduced to A+B Z modulo the monic quadratic
specified by X,Y. Any third root forces the quadratic norm to vanish. -/
theorem norm_zero {x y z a b : F}
    (eq : x^2+y^2+z^2+x*y*z=4) (remainder : a+b*z=0) :
    a^2 - x*y*a*b + (x^2+y^2-4)*b^2=0 := by
  linear_combination b^2 * eq + (a - b*z - x*y*b) * remainder

/-- Horner step over the quadratic quotient, written at a root. -/
theorem step {x y z : F} (a b c : F) (eq : x^2+y^2+z^2+x*y*z=4) :
    c + z*(a+b*z) = (c - b*(x^2+y^2-4)) + (a-b*x*y)*z := by
  linear_combination b * eq

#print axioms vanishes
#print axioms triple
#print axioms norm_zero
#print axioms step

end FermatTripleRoots
