import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatHeckeRows

/-- The neighboring column u = n v - w has the right inequalities
and the same oriented determinant. -/
theorem neighbor (a b c e n q : ℤ) (ha : b < a) (hb : 0 ≤ b)
    (hc : 0 < c) (he : c < e) (hn : (n-1)*c < e)
    (h : e ≤ n*c) (det : a*e-b*c=q) :
    a < n*a-b ∧ 0 ≤ n*c-e ∧ n*c-e < c ∧ (n*a-b)*c-a*(n*c-e)=q := by
  have n2 : 2 ≤ n := by
    by_contra! bad
    have one : n ≤ 1 := by omega
    nlinarith [mul_le_mul_of_nonneg_right one hc.le]
  refine ⟨?_, by omega, by linarith, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right n2 (show 0 ≤ a by omega)]
  · linear_combination det

theorem bound (a b c e q : ℕ) (ha : b < a) (he : c < e)
    (det : a*e=b*c+q) : a ≤ q ∧ e ≤ q := by
  constructor
  · nlinarith only [det, Nat.mul_le_mul_left a he, Nat.mul_le_mul_right c ha.le]
  · nlinarith only [det, Nat.mul_le_mul_right e ha, Nat.mul_le_mul_left b he.le]

theorem short (a c q H K m g : ℕ) (ha : a ≤ q) (hc : c ≤ q)
    (hh : H ≤ m) (hk : K ≤ m) (range : 2*q*m < g) : a*H+c*K < g := by
  nlinarith only [Nat.mul_le_mul ha hh, Nat.mul_le_mul hc hk, range]

variable {k : Type*} [Field k]

/-- The two coordinates obtained by clearing the fractional substitution. -/
theorem inverse (a b c e q h t : k) (det : a*e-b*c=q)
    (change : t*(b*h+e)=a*h+c) :
    h*(a-b*t)=e*t-c ∧ (b*h+e)*(a-b*t)=q ∧ (a*h+c)*(a-b*t)=t*q := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -change
  · linear_combination det - b*change
  · linear_combination t*det - a*change

/-- The even part of the three-term deficit already detects the whole
deficit by a translation and the degree bound (the latter used separately). -/
theorem shift (D : k → k → k) (cyc : ∀ x y, D x y = D y (-x-y))
    (swap : ∀ x y, D x y = -D y x)
    (odd : ∀ x y, D x (-y) = -D x y) (x y : k) :
    D x y = D (x+y) y := by
  calc
    D x y = D y (-x-y) := cyc x y
    _ = -D y (x+y) := by rw [show -x-y=-(x+y) by ring, odd]
    _ = D (x+y) y := (swap _ _).symm

/-- Two paths through the interior ray have the same intermediate
cusp and the same residue label modulo the prime determinant. -/
theorem ray (a b c e r n : k) (x : a*r=b) (y : c*r=e) :
    (n*c-a)*r=n*e-b := by rw [sub_mul, mul_assoc, x, y]

#print axioms neighbor
#print axioms bound
#print axioms short
#print axioms inverse
#print axioms shift
#print axioms ray
end FermatHeckeRows
