import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatBinomialMoments

variable {K : Type*} [Field K]

/-- The alternating product makes the odd part the logarithm through
degree six. Here a and b are the coefficients in degrees three and five
after removal of the linear term. -/
theorem exp_ratio (two : K) (h : 2*two=1) (a b : K) :
    let f₃ := -a
    let f₄ : K := 0
    let f₅ := -b
    let f₆ := a^2*two
    f₃+a=0 ∧ f₄=0 ∧ f₅+b=0 ∧ f₆+f₃*a+a^2*two=0 ∧
      2*f₆+a*f₃=0 := by
  dsimp
  exact ⟨by ring, rfl, by ring, by linear_combination a^2*h, by linear_combination a^2*h⟩

/-- The torsion reference at index two determines the cancellation
at index four. No division by a leading target digit is needed. -/
theorem descent (α β D₂ D₃ R₄ R₅ Q : K)
    (d : D₂ ≠ 0) (b : β ≠ 0) (ref : D₃ = -Q*D₂)
    (first : α*D₂+β*D₃=0) (second : α*R₄+β*R₅=0) :
    R₅+Q*R₄=0 := by
  rw [ref] at first
  apply (mul_eq_zero.mp (show D₂*β*(R₅+Q*R₄)=0 by
      linear_combination D₂*second - R₄*first)).resolve_left
  exact mul_ne_zero d b

/-- Conversion of the coefficient ratio to the binomial equation. -/
theorem moment (u r B l₃ z₃ z₆ W₂ W₅ : K)
    (norm : u*(1+r)=1)
    (cubic : 3*l₃=r*(1+r)*B)
    (ratio : 2*z₆+l₃*z₃=0)
    (second : W₂ = -(u^2*z₃)) (fifth : W₅ = -(u^5*z₆)) :
    6*W₅+B*u*(1-u)*W₂=0 := by
  rw [second, fifth]
  linear_combination -3*u^5*ratio + u^5*z₃*cubic + u^3*z₃*B*(u*r+1)*norm

/-- Total pole budget in the nonsplit case with up to nine points
at each of the two sixth roots. -/
theorem count (p x y z h : ℕ) (form : p % 6 = 5)
    (degree : x+y+z+2*h ≤ p-6) (lo : 5 ≤ h) (hi : h ≤ 9) :
    (x-3)+(y-3)+max 2 (z-1)+(4*h-14) < p-2 := by
  omega

theorem remaining (p x y z h : ℕ) (hp : 17 ≤ p)
    (hx : x ≤ 3) (hy : y ≤ 3) (hz : z ≤ 3) (hh : h ≤ 3) :
    (x-1)+(y-1)+(z-1)+2*(2*h-3) < p-2 := by omega

/-- The half-interval graph at the new endpoint. -/
theorem precision (g j n loss : ℕ) (twice : 2*n ≤ j) (fact : loss ≤ n) :
    2*(2*g*n+loss)+j ≤ 2*(j*(g+1)) := by
  have h := Nat.mul_le_mul_left g twice
  nlinarith only [h, twice, fact]

#print axioms exp_ratio
#print axioms descent
#print axioms moment
#print axioms count
#print axioms remaining
#print axioms precision

end FermatBinomialMoments
