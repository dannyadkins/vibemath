import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatHomogeneous

variable {K : Type*} [Field K]

/-- Extra full period in the degree of the acting operator. -/
theorem extra_period (q : K) (P N : ℕ) (h : q^P = 1) : q^(N+P) = q^N := by
  rw [pow_add,h,mul_one]

theorem available (p N : ℕ) : p-3 ≤ N+(p-1) := by omega

theorem swap (x y a b : K) (h : x*a + y*b = 0) : y*b = -(x*a) := by
  linear_combination h

theorem quadratic (w Z : K) (hw : w^2-w+1 = 0) :
    (Z-1)^2 - (w*Z-(1-w))*((1-w)*Z-w) = -3*Z := by
  linear_combination (Z+1)^2*hw

theorem cubic (w Z : K) (hw : w^2-w+1 = 0) :
    (1-Z)*(w*Z-(1-w))*((1-w)*Z-w) = 1-Z^3 := by
  linear_combination (Z-1)*(Z+1)^2*hw

/-- Weight of a direct column after homogeneous multiplication. -/
theorem direct (i k l j t r b : ℤ)
    (hd : j-l = 2*r+3*b)
    (hk : (i-l-k)%3=0) (ht : (t-r)%3=0) :
    (i+k+t-(2*i-j))%3=0 := by omega

theorem reflected (i k l j p t r b : ℤ)
    (hd : j-l = 2*r+3*b)
    (hk : (i-l-k)%3=0) (ht : (t-r)%3=0) :
    (p+l-i-k+t-(p-2*i-j))%3=0 := by omega

/-- Low terms from the other end cannot reach the three test powers. -/
theorem below (i k l j t : ℤ)
    (hi : 4 ≤ i) (hk : 0 ≤ k) (ht : t ≤ j-l) :
    l-1-i-k+t < j-3 := by omega

theorem above (s S i k l t p : ℤ)
    (h : s+3 ≤ p-2*S) (hi : i ≤ S) (hk : k ≤ i-l)
    (hl : 2 ≤ l) (ht : 0 ≤ t) : s < p+l-i-k+t := by omega

theorem isolated (s i k t : ℤ)
    (hi : s ≤ i) (hk : 0 < k) (ht : 0 ≤ t) : s < i+k+t := by omega

theorem nowrap (S i k l t j p : ℤ)
    (hi : i ≤ S) (hk : k ≤ i-l) (hl : 2 ≤ l) (ht : t ≤ j-l)
    (hp : j+3 ≤ p-2*S) : i+k+t < p+1 := by omega

theorem wrapped (R i k l t j p : ℤ)
    (hi : i ≤ R) (hk : k ≤ i-l) (hl : 2 ≤ l) (ht : t ≤ j-l)
    (hp : 2*R ≤ p-9) : i+k+t-(p+1) < j-3 := by omega

theorem reflect_low (i l j t : ℤ)
    (hi : 4 ≤ i) (ht : t ≤ j-l) : l-1-i+t < j-3 := by omega

#print axioms wrapped
#print axioms reflect_low
theorem odd_range (s h g : ℤ) (hs : s < h) (hh : h ≤ g-3) :
    s ≤ g-3 := by omega

#print axioms extra_period
#print axioms available
#print axioms swap
#print axioms quadratic
#print axioms cubic
#print axioms direct
#print axioms reflected
#print axioms below
#print axioms above
#print axioms isolated
#print axioms nowrap
#print axioms odd_range
end FermatHomogeneous
