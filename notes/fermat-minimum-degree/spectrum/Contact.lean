import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace FermatContact

/-- In the cubic Fourier chart the osculating conic has t = c s². -/
def c (p : ℚ) : ℚ := -(p-1)/2

theorem second_coefficient (p : ℚ) : p*(p-1)/2 + p*c p = 0 := by
  unfold c
  ring

/-- The three terms have (s,t)-bidegrees (5,0), (3,1), and (1,2). -/
theorem fifth_coefficient (p : ℚ) :
    p*(p-1)*(p-2)*(p-3)*(p-4)/120 +
    p*(p-1)*(p-2)*(p-3)/6*c p +
    p*(p-1)*(p-2)/2*(c p)^2 =
    p*(p-2)*(p-1)*(p+1)*(2*p-1)/40 := by
  unfold c
  ring

theorem contact_ends_at_five (p : ℚ) (hp : 2 < p) :
    0 < p*(p-2)*(p-1)*(p+1)*(2*p-1)/40 := by
  have h₀ : 0 < p := by linarith
  have h₁ : 0 < p - 1 := by linarith
  have h₂ : 0 < p - 2 := by linarith
  have h₃ : 0 < 2*p - 1 := by linarith
  positivity

#print axioms second_coefficient
#print axioms fifth_coefficient
#print axioms contact_ends_at_five

end FermatContact
