import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The CAT(0) step in the finite-alphabet crossing lemma.
   All quantities other than t are squared distances. -/
namespace FiniteCrossing

theorem right_hinge {a b d t : ℝ} (pos : 0 < t)
    (comparison : b + t^2 * a ≤ (1-t)*b + t*d - t*(1-t)*a) :
    a + b ≤ d := by
  apply le_of_mul_le_mul_left _ pos
  linarith only [comparison]

/-- a is the original endpoint distance squared. b and c are the two
transverse moves, d and e the two cross diagonals and f the final
endpoint distance squared. Fractions u, v can differ. -/
theorem crossing {a b c d e f u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (left : b + u^2*a ≤ (1-u)*b + u*d - u*(1-u)*a)
    (right : c + v^2*a ≤ (1-v)*c + v*e - v*(1-v)*a)
    (quad : d + e ≤ b + a + c + f) (path : f ≤ a) : f = a := by
  have l := right_hinge hu left
  have r := right_hinge hv right
  linarith only [l,r,quad,path]

#print axioms right_hinge
#print axioms crossing
end FiniteCrossing
