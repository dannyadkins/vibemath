import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatCuspParity

theorem range (s p R : Int) (big : 16001 ≤ s) (lo : s ≤ R)
    (gap : 2*R+s+3 ≤ p) : s ≤ (p-1)/2 - 3 ∧ s+2 < p := by omega

/-- Powers after a multiplier of degree j-l in the normalized equation. -/
theorem window (p R s j l r i t : Int)
    (gap : 2*R+s+3 ≤ p) (hs : s ≤ r) (hr : r ≤ R)
    (hj : j ≤ s) (hl : 2 ≤ l)
    (hi : 0 ≤ i ∧ i ≤ r-l) (ht : 0 ≤ t ∧ t ≤ j-l) :
    s ≤ r+i+t ∧ r+i+t ≤ p ∧ s < p+l-r-i+t ∧ p+l-r-i+t ≤ p ∧
    (r+i+t = s → r = s ∧ i = 0 ∧ t = 0) := by omega

theorem phases (p r i j : Int) (hp : p % 3 = 2) (hc : (r-j-i) % 3 = 0) :
    (r+i+j)%3 = (2*r)%3 ∧ (p+2*j-r-i)%3 = (-1-2*r)%3 := by omega

theorem singleton (r : Int) :
    (2*r)%3 = (-1-2*r)%3 ↔ r%3 = 2 := by omega

theorem obstruction (s R p : Int) (big : 16001 ≤ s) (par : s % 2 = 0)
    (gap : 2*R+s+3 ≤ p) (zeros : s+3+1 ≤ 2*(R-s+1)) :
    64013 ≤ p ∧ 24005 ≤ R+1 := by omega

theorem fixed (s R p : Int) (big : 16001 ≤ s) (par : s % 2 = 0)
    (phase : s % 3 = 2) (high : s ≤ R)
    (gap : 2*R + s + 1 + s % 3 + 2 ≤ p) :
    48017 ≤ p ∧ 16005 ≤ R+1 := by omega

theorem bidegrees (p j r i : Int) :
    (r+i-j) + (p-r-i) = p-j ∧ p-(p+j-r-i) = r+i-j := by omega

variable {K : Type*} [Field K]

theorem cube (w : K) (hw : w^2-w+1 = 0) : (-w)^3 = 1 := by
  linear_combination -(w+1)*hw

theorem weight (w a b : K) (hw : w^2-w+1 = 0) :
    b + (1-w)*a = -w*(a + (1-w)*(-a-b)) := by
  linear_combination (a+b)*hw

theorem parity (x y : K) (h : x = y) (anti : x = -y) (two : (2:K) ≠ 0) :
    x = 0 := by
  apply (mul_eq_zero.mp (show (2:K)*x = 0 by linear_combination h + anti)).resolve_left two

#print axioms range
#print axioms window
#print axioms phases
#print axioms singleton
#print axioms obstruction
#print axioms fixed
#print axioms bidegrees
#print axioms cube
#print axioms weight
#print axioms parity

end FermatCuspParity
