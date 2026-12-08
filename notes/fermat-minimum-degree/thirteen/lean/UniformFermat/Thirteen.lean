module

public import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace UniformFermat.Thirteen

variable {R : Type*} [CommRing R]

/-- The affine model for the Snyder quotient in Tzermias, Proposition 3.1. -/
def quartic (r s : R) : R := r^4 - 4*s*r^2 - 3*s*r + 4*r + s^3 + 2*s^2 + s + 3

def quadratic (t u : R) : R := u^2 + (t^3 - 4*t - 4)*u + 2*t^2 + 5*t + 6

/-- The simplified model of LMFDB curve 28561.a.371293.1. -/
def sextic (t : R) : R := t^6 - 8*t^4 - 8*t^3 + 8*t^2 + 12*t - 8

theorem project_from_node (t u : R) :
    quartic (u-1) (t*u) = u^2 * quadratic t u := by
  unfold quartic quadratic
  ring

theorem complete_square (t u : R) :
    (2*u+t^3-4*t-4)^2 - sextic t = 4 * quadratic t u := by
  unfold quadratic sextic
  ring

theorem lmfdb_minimal_model (t v : R) :
    (2*v+t^3)^2 - sextic t = 4*(v^2+t^3*v - (-2*t^4-2*t^3+2*t^2+3*t-2)) := by
  unfold sextic
  ring

/-- Separates the cyclotomic points from the degree-six orbit on the line. -/
theorem line_factorization (x : R) :
    x^13 + (1-x)^13 - 1 =
      13*x*(x-1)*(x^2-x+1)^2*(x^6-3*x^5+8*x^4-11*x^3+8*x^2-3*x+1) := by ring

theorem residual_invariant (x : R) :
    let z := x*(1-x)
    x^6-3*x^5+8*x^4-11*x^3+8*x^2-3*x+1 = 1-3*z+5*z^2-z^3 := by
  dsimp
  ring

end UniformFermat.Thirteen
