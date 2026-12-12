import Std

namespace FermatEdgeGcd

def k (s t : Int) : Int := 1 + (s + t - 1) % 3

theorem endBounds (p h s : Int) (size : 2*h + 3 ≤ p) (col : s < h) :
    7 ≤ p - 2*s + 2 ∧ 5 ≤ p - 2*s ∧ 3 ≤ p - 2*s - 2 ∧
    2*s + 1 ≤ p - 4 := by omega

theorem indexBound (s S p : Int) (least : s ≤ S)
    (first : s + k s 1 + 2 ≤ p - 2*S) :
    3*s + 3 ≤ p := by
  unfold k at *
  omega

theorem smallerOffsets (s : Int) :
    k s (-3) - 6 < k s 1 + 2 ∧ k s (-1) - 2 < k s 1 + 2 ∧
    (k s 0 < k s 1 + 2 ↔ s % 3 ≠ 0) := by
  unfold k
  omega

theorem entry (s t p : Int) (lo : 4 ≤ s)
    (ht : t = -3 ∨ t = -1 ∨ t = 0) (bound : 3*s + 3 ≤ p) :
    1 ≤ k s t ∧ k s t ≤ 3 ∧ k s t ≤ s + t ∧
    (s + t + k s t + k s t) % 3 = 0 ∧
    s+t+k s t ≤ s+3 ∧ s+3 < p := by
  unfold k
  omega

theorem cutoff (p s h : Int) (col : s < h) (bound : 3*s + 3 ≤ p)
    (range : p ≤ 48005 ∨ h ≤ 16001) : s ≤ 16000 := by omega

theorem onePlace (h d : Int) (mass : 2*h ≤ d)
    (range : d ≤ 32003) : h ≤ 16001 := by omega

/-- The three transitions in the integer recursion, including the truncation. -/
theorem steps (n j r N : Int) (support : (2*j - n - r) % 3 = 0)
    (degree : r ≤ 2*n - j) (out : N < n + r) :
    ((2*j - (n+1) - (r-1)) % 3 = 0 ∧ r-1 ≤ 2*(n+1)-j ∧ N < (n+1)+(r-1)) ∧
    ((2*j - (n+1) - (r+2)) % 3 = 0 ∧ r+2 ≤ 2*(n+1)-j ∧ N < (n+1)+(r+2)) ∧
    ((2*(j+1) - (n+1) - (r+1)) % 3 = 0 ∧ r+1 ≤ 2*(n+1)-(j+1) ∧
      N < (n+1)+(r+1)) := by omega

def padded (a b : Int) : Int := a+b+1-(a+b)%2

theorem pad (p a b h : Int) (odd : p % 2 = 1)
    (hb : 0 ≤ b) (ha : b ≤ a) (hi : a+b ≤ 63)
    (mass : 2*h+a+b ≤ p-2) :
    1 ≤ padded a b ∧ padded a b ≤ 63 ∧ padded a b % 2 = 1 ∧
    a ≤ padded a b ∧ b ≤ padded a b / 2 ∧ 2*h + padded a b ≤ p-2 := by
  unfold padded
  omega

theorem rowGap (p m h t s j : Int) (mass : 2*h+m ≤ p-2) (col : s < h)
    (high : j ≤ m+3-2*t) : j < p - 2*s - 2*t := by omega

theorem rowPrecision (m t s j p : Int) (hp : 10000 < p) (hi : m ≤ 63)
    (ht : -3 ≤ t) (high : j ≤ m+3-2*t) (col : m+8 < s) :
    j ≤ m+9 ∧ j < s+1 ∧ m+10 < p := by omega

theorem highEnd (p r s : Int) (lo : 16001 ≤ s)
    (first : s + k s 1 + 2 ≤ p - 2*r) :
    2*(r+1) ≤ p-16003 := by
  unfold k at *
  omega

theorem newton (p h l a e : Int) (hp : 48005 < p) (mass : 2*h ≤ p-2)
    (i : l ≤ h) (ea : p-16003 < 2*e) (positive : 1 ≤ a)
    (high : 2*l > p-16003 → 2 ≤ a) : l < e*a := by
  by_cases b : 2*l > p-16003
  · have h2 := Int.mul_le_mul_of_nonneg_left (high b) (by omega : 0 ≤ e)
    omega
  · have h1 := Int.mul_le_mul_of_nonneg_left positive (by omega : 0 ≤ e)
    omega

theorem imageDim (e f d : Int) (pos : 0 < e) (hf : 0 < f)
    (even : f % 2 = 0) (deg : d = e*f) :
    (f = 2 ∧ 2*((e+1)/2) ≤ d/2+1) ∨ (4 ≤ f ∧ 2*e ≤ d/2) := by
  by_cases h : f = 2
  · subst f
    left
    omega
  · have h4 := Int.mul_le_mul_of_nonneg_left (by omega : 4 ≤ f) (by omega : 0 ≤ e)
    right
    omega

#print axioms imageDim
#print axioms highEnd
#print axioms newton
#print axioms endBounds
#print axioms indexBound
#print axioms smallerOffsets
#print axioms entry
#print axioms cutoff
#print axioms onePlace
#print axioms steps
#print axioms pad
#print axioms rowGap
#print axioms rowPrecision

end FermatEdgeGcd
