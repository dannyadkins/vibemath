import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FermatPeriodShift

variable {K : Type*} [Field K]

/-- The two translation factors through degree one. -/
theorem translations (p t : K) (hp : p ≠ 0) :
    (p+t)/p = 1 + t/p ∧ (p-t)/p = 1 - t/p := by
  constructor <;> field_simp

/-- Comparing the first two period coefficients at two offsets
eliminates the highest pair, given its common leading factor. -/
theorem highest (x y a b h e f g c d r s : K) (hc : c ≠ 0)
    (hd : d ≠ 0) (diff : h-e ≠ f-g)
    (top : c*x+c*y=0)
    (one : r*x+s*y+a+d*(h*x+e*y)=b)
    (two : r*x+s*y+a+d*(f*x+g*y)=b) :
    x=0 ∧ y=0 := by
  have sum : x+y=0 := by
    apply (mul_eq_zero.mp (show c*(x+y)=0 by rw [mul_add,top])).resolve_left hc
  have eq : d*((h-e)-(f-g))*x=0 := by
    linear_combination one - two - d*(e-g)*sum
  have hx := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero hd (sub_ne_zero.mpr diff))
  rw [hx,zero_add] at sum
  exact ⟨hx,sum⟩

/-- The harmonic difference distinguishes the first two offsets. -/
theorem harmonic (x : K) :
    (x+1)⁻¹ - x⁻¹ ≠ 0 := by
  rw [sub_ne_zero,ne_eq,inv_inj]
  exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero x).symm))

/-- Ratios yielding the next forward difference. -/
theorem step (x t k : K) (a : x+k ≠ 0) (b : x+k+1-t ≠ 0) :
    (x+1)/(x+k+1-t)-1 = (t-k)/(x+k+1-t) ∧
    (x+t)/(x+k)-1 = (t-k)/(x+k) := by
  constructor <;> field_simp <;> ring

/-- Arithmetic of the denominator and the decay from row differences. -/
theorem count (J : ℤ) :
    J*(2*J+2)+2*(J*(J-1)/2 + J*(J+2)) = 5*J*(J+1) ∧
    5*J*(J+1)-(2*J+1)*(J+1)-J = 3*J^2+J-1 := by
  have d : J*(J-1)%2 = 0 := by
    rw [Int.mul_emod,Int.sub_emod]
    have : 0 ≤ J%2 ∧ J%2 < 2 := by omega
    rcases (show J%2 = 0 ∨ J%2 = 1 by omega) with h|h <;> simp [h]
  constructor
  · have eq : 2*(J*(J-1)/2)=J*(J-1) := by omega
    linear_combination eq
  · ring

theorem budget (g B J L : ℤ) (positive : 1 ≤ J) (nonneg : 0 ≤ B)
    (loss : L < g) (hyp : 2*B+3*J*(J+1) ≤ g) :
    2*J+1 < 2*g ∧ 3*J^2+J-1+B < 2*g-max B L-B-(2*J+1) := by
  have bound : 2*B+3*J^2+3*J ≤ g := by
    calc
      _ = 2*B+3*J*(J+1) := by ring
      _ ≤ g := hyp
  have h : 0 ≤ J^2 := sq_nonneg J
  omega

#print axioms translations
#print axioms highest
#print axioms harmonic
#print axioms step
#print axioms count
#print axioms budget
end FermatPeriodShift
