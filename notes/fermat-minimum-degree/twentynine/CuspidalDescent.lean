import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

namespace FermatCuspidalDescent

variable {R : Type*} [CommRing R]

/-- Constant second differences on an interval determine all its values. -/
theorem second_difference_interval (f : ℕ → R) (n : ℕ) (a b c : R)
    (zero : f 0 = c) (one : f 1 = a+b+c)
    (step : ∀ i, i+2 ≤ n → f (i+2) = 2*f (i+1) - f i + 2*a) :
    ∀ i, i ≤ n → f i = a*(i : R)^2 + b*i + c := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    match i with
    | 0 => simpa using zero
    | 1 => simpa using one
    | i+2 =>
      rw [step i hi, ih (i+1) (by omega) (by omega), ih i (by omega) (by omega)]
      push_cast
      ring

/-- Symmetric coordinates of weights one, two and three. -/
def cuspForm (e s b c : R) : R :=
  (e - 2) * (s^3*c + b^3) + (s*b)^2 + (e^2 - 5*e + 4)*s*b*c + (e-1)^3*c^2

theorem product_formula (e x y z : R) :
    cuspForm e (x+y+z) (x*y+y*z+z*x) (x*y*z) =
      (x^2+e*x*y+y^2)*(y^2+e*y*z+z^2)*(z^2+e*z*x+x^2) := by
  unfold cuspForm
  ring

theorem cusp_chart (e s u : R) :
    cuspForm e s 1 (s*u) =
      (e-2)*(1+s^4*u+s^2*(u*(e-3)+u^2*(e^2-e+1))) + s^2*(1-u)^2 := by
  unfold cuspForm
  ring

theorem cube_root_chart (e s u : R) :
    cuspForm e s (s^2*u) 1 =
      (e-1)^3 + s^3*((e-2)+(e^2-5*e+4)*u) + s^6*((e-2)*u^3+u^2) := by
  unfold cuspForm
  ring

theorem pole_value (e t : R) :
    cuspForm e (1-t) (-t) 0 = t^2*(1-e*t+t^2) := by
  unfold cuspForm
  ring

#print axioms second_difference_interval
#print axioms product_formula
#print axioms cusp_chart
#print axioms cube_root_chart
#print axioms pole_value

end FermatCuspidalDescent
