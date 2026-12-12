import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatMixed

theorem window (p m h t s k : ℤ)
    (ht : -1 ≤ t) (hh : m+2*h ≤ p-6)
    (hs : s < h) (hk : k ≤ s+t) :
    m+7-2*t < p-t-s-k ∧ m+7-2*t ≤ m+9 := by omega

theorem pole (p m h : ℤ) (hh : m+2*h ≤ p-6) (large : 10 ≤ h) :
    p ≥ m+26 ∧ m+1 < p-2 ∧ m+10 < p := by omega

variable {K : Type*} [Field K]

theorem paired (x y t d : K) (h : d^2 = -3) :
    (d*x*(1+t)+y*(1-t))*(d*x*(1+t)-y*(1-t)) =
        -3*x^2*(1+t)^2-y^2*(1-t)^2 := by
  linear_combination x^2*(1+t)^2*h

theorem three_modes (w x y z : K) (hw : w^2+w+1=0)
    (hp : (3:K) ≠ 0)
    (h0 : x+y+z=0) (h1 : x+w*y+w^2*z=0) (h2 : x+w^2*y+w*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  have hx : 3*x = 0 := by
    linear_combination h0 + h1 + h2 - (y+z)*hw
  have hy : 3*y = 0 := by
    linear_combination h0 + w^2*h1 + w*h2 -
      (x+2*(w-1)*y+(w^2-w+1)*z)*hw
  have hxe := (mul_eq_zero.mp hx).resolve_left hp
  have hye := (mul_eq_zero.mp hy).resolve_left hp
  exact ⟨hxe,hye,by simpa only [hxe,hye,zero_add] using h0⟩

#print axioms window
#print axioms pole
#print axioms paired
#print axioms three_modes
end FermatMixed
