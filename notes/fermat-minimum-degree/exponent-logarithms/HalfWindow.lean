import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatHalfWindow
variable {K : Type*} [Field K]

/-- The coefficient of W7 is independent of the lower triangle. -/
theorem eliminate (s j a b c d e h x y z w5 w7 w9 : K)
    (hw : w5 = h*j*x) (hv : w7 = a*s*j*x+b*j*y)
    (hu : w9 = c*s^2*j*x+d*s*j*y+e*j*z) :
    h*b*w9 - h*d*s*w7 + (d*a-b*c)*s^2*w5 - h*b*e*j*z = 0 := by
  linear_combination h*b*hu - h*d*s*hv + (d*a-b*c)*s^2*hw

theorem cost (p d : ℕ) (deg : 2*d ≤ p+55) (hp : 10000 < p) :
    8+(2*d-6*11)<p-2 ∧ 2*d+4≤p+59 := by omega

theorem node (s : ℕ) :
    min 7 (2*s-7) ≤ s ∧
    (4 ≤ s → min 7 (2*s-7)+7 ≤ 2*s) ∧
    (8 ≤ s → min 7 (2*s-7)+9 ≤ 2*s) := by omega

/-- Savings for the two transpositions, with the three cusp counts
    already ordered. The first swap fixes the heaviest cusp. -/
theorem swaps (A B C : ℕ) (ab : B ≤ A) (bc : C ≤ B) :
    (A-3)+2*(B-3)+A ≤ 2*(A+B+C) ∧
    (3 ≤ A → 2*(A-3)+(C-3)+6+3*C ≤ 2*(A+2*C)) ∧
    2*(A-3)+(B-3) ≤ 2*(A+B+C) := by omega

theorem reflect (A C q : ℕ)
    (cases : (111 ≤ A ∧ q+3*C ≤ 53) ∨ (71 ≤ A ∧ q+3*C ≤ 33)) :
    2*q+2+(C-3) ≤ A-3 := by omega

theorem separate (a c q : ℕ) (gap : 2*q+2+c ≤ a) :
    3*(q+1) ≤ a-c+q+1 := by omega

theorem forcePair (p a b T M : ℕ)
    (hp : 10000 < p) (ha : a ≤ 110) (hb : b ≤ a)
    (torus : T ≤ M) (budget : 2*M ≤ p+55) :
    2+2*(a-3)+(b-3)+T < p-2 := by omega

theorem restrict (A B C q : ℕ) (ab : B ≤ A) (bc : C ≤ B)
    (cost : q+2*(A+B+C) ≤ 39+2*(A-3)+(B-3))
    (symm : A ≤ 39 ∨ B = C)
    (nosplit : B = C → A-3 < 2*q+2+(C-3)) :
    A ≤ 70 ∧ 2*(A-3)+(B-3) ≤ 141 := by omega

theorem orbit (s : ℕ)
    (small : 6*(2*s-min 7 (2*s-7)) ≤ 45) : s ≤ 7 := by omega

theorem six (A B C q : ℕ) (ab : B ≤ A) (_bc : C ≤ B)
    (small : q+2*(A+B+C) ≤ 3+2*(A-3)+(B-3)) :
    A ≤ 1 ∧ q ≤ 3 := by omega

theorem triple (A B C q s : ℕ) (ab : B ≤ A) (bc : C ≤ B)
    (pos : 7 ≤ s) (cost : q+2*(A+B+C)+3*(s+6) ≤ 45+2*(A-3)+(B-3))
    (nosplit : B = 0 → 3 < A → A-3 < 2*q+2) :
    s ≤ 9 ∧ A ≤ 4 ∧ q ≤ 6 ∧
    (A = 4 → q = 0 ∧ s = 7 ∧ B = 0) := by omega

theorem ends (s a r l : K)
    (left : s = 1+a+r) (right : s = 1+a+l) (rev : r*l=1) :
    r = 1 ∨ r = -1 := by
  have he : r = l := by linear_combination right-left
  rw [← he] at rev
  have : (r-1)*(r+1)=0 := by linear_combination rev
  rcases mul_eq_zero.mp this with h|h
  · left; linear_combination h
  · right; linear_combination h

theorem standard (p h k : ℤ) (cost : p ≤ 4*h+k-10)
    (size : 2*(2*h+k) ≤ p+159) (hk : 0 ≤ k) :
    -139 ≤ 4*h-p ∧ 4*h-p ≤ 159 := by omega

theorem precision (p h n : ℤ) (hp : 10000 < p) (lam : -139 ≤ 4*h-p)
    (hn : n ≤ 200) :
    3*n < h-4 ∧ 12*n+200 < p := by omega

#print axioms eliminate
#print axioms cost
#print axioms node
#print axioms swaps
#print axioms reflect
#print axioms separate
#print axioms forcePair
#print axioms restrict
#print axioms orbit
#print axioms six
#print axioms triple
#print axioms ends
#print axioms standard
#print axioms precision
end FermatHalfWindow
