import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FermatSixthJets

variable {K : Type*} [Field K]

theorem cubic (x w : K) (h : w^2-w+1 = 0) :
    (x-(1-w))^3 - (x-w)^3 = -3*(w-(1-w))*x*(1-x) := by
  linear_combination (2*w-1)*h

theorem base (z a : K) (h : 1-z*a ≠ 0) :
    z*(1-a)/(1-z*a)-1=(z-1)/(1-z*a) := by
  field_simp
  ring

/-- All the powers in the reflected block have positive representatives. -/
theorem gap (p h s : ℤ) (size : 2*h+7 ≤ p) (hs : s < h)
    (t : ℤ) (ht : t ≤ 1) : 7 ≤ p-2*s-2*t := by omega

/-- A plus column and a reflected column meeting at the same power of Z. -/
theorem opposite (s k i l p t : ℤ) (hp : p % 3 = 2)
    (hk : (s+t-k) % 3 = 0) (hl : (i+t-l) % 3 = 0)
    (overlap : s+k = p-t-i-l) : i % 3 = (2*s-2) % 3 := by omega

/-- No later column in the same block contributes at the first possible power. -/
theorem first (s k i l : ℤ) (hk : k ≤ 3) (hl : 0 < l)
    (hi : s < i) (same : s % 3 = i % 3) : s+k < i+l := by omega

def off (s t : ℤ) : ℤ := (s+t-1)%3+1+2*t

/-- The first two offsets must be strictly smaller than the largest. -/
theorem offsets (s : ℤ) :
    off s (-3) < off s 1 ∧ off s (-1) < off s 1 := by
  unfold off
  omega

theorem obstruction (s p S : ℤ) (hb : s + off s 1 ≤ p - 2*S) :
    s + off s (-3) < p - 2*S ∧ s + off s (-1) < p - 2*S :=
  ⟨lt_of_lt_of_le (add_lt_add_right (offsets s).1 s) hb,
   lt_of_lt_of_le (add_lt_add_right (offsets s).2 s) hb⟩

#print axioms cubic
#print axioms base
#print axioms gap
#print axioms opposite
#print axioms first
#print axioms offsets
#print axioms obstruction
end FermatSixthJets
