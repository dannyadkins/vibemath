import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatEdges

def b (a : ℤ) := max 1 (a-2)

theorem count (a : ℤ) : b a = a+1-min a 3 := by
  unfold b
  omega

theorem budget (p d a c e q : ℤ)
    (hs : a+c+e+2*(d+4) ≤ p-6)
    (hq : q = b a + b c + b e + 4*d+3-p) :
    q ≤ 2*d-8-min a 3-min c 3-min e 3 := by
  rw [count, count, count] at hq
  omega

theorem cases (p d a c e q : ℤ)
    (ha : a ≥ c) (hc : c ≥ e) (he : e ≥ 0)
    (hp : p ≥ 71) (hd : d ≤ 14)
    (hs : a+c+e+2*(d+4) ≤ p-6)
    (hq : q = b a + b c + b e + 4*d+3-p) :
    q ≤ 2*d-11 ∧ (2*d-17 < q → b e = 1) ∧
    (2*d-14 < q → b c = 1 ∧ b e = 1) := by
  have hu := budget p d a c e q hs hq
  unfold b at *
  omega

theorem precision (d p s : ℤ) (h : 2*(d+4) ≤ p-6) (hs : s ≤ 2) :
    2*d ≤ 2*d+3-2 ∧ 2*d ≤ 2*d+3-s ∧ 2*d < p+1 := by omega

variable {K : Type*} [Field K]

theorem different (d r t : K)
    (h : 5*(2*d-1)*r = -(d-2)*(d-3))
    (g : 5*(2*d-3)*t = -(d-3)*(d-4))
    (hn : (2:K) ≠ 0) (hd : d-3 ≠ 0) (he : d+1 ≠ 0) :
    t-r ≠ 0 := by
  intro eq
  have hh : 2*(d-3)*(d+1) = 0 := by
    linear_combination (2*d-3)*h - (2*d-1)*g + 5*(2*d-3)*(2*d-1)*eq
  exact (mul_ne_zero (mul_ne_zero hn hd) he) hh

/-- The two quintic comparisons force equal cubes in the exceptional case. -/
theorem same_cube (x y u : K)
    (ha : x*y = 27)
    (hx : u*(9-x) = 2*(27+x^2))
    (hy : u*(9-y) = 2*(27+y^2))
    (hu : u ≠ 0) (ht : (2:K) ≠ 0) (hn : (9:K) ≠ 0) :
    x = y := by
  have hh : 2*9*(x-y)*(x+y) = 0 := by
    linear_combination (9-x)*hy - (9-y)*hx + 2*(x-y)*ha
  rcases mul_eq_zero.mp hh with h|h
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero ht hn))
  · have hl : u*(x-y) = 0 := by
      linear_combination hy - hx - 2*(x-y)*h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hu)

theorem quadratic (s t x y : K)
    (hs : s ≠ 0)
    (hx : x = s^3) (hy : t^3*y = x) (he : x = y) :
    t^3 = 1 := by
  have hn : x ≠ 0 := hx.symm ▸ pow_ne_zero 3 hs
  rw [← he] at hy
  exact mul_right_cancel₀ hn (by rw [hy, one_mul])

theorem cube_cases (s t : K)
    (h : (t^3-1)*(s^3-3*s*t) = 0) : t^3 = 1 ∨ s = 0 ∨ s^2 = 3*t := by
  have hr : s^3-3*s*t=s*(s^2-3*t) := by ring
  rw [hr, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  exact h

#print axioms cube_cases
#print axioms count
#print axioms budget
#print axioms cases
#print axioms precision
#print axioms different
#print axioms same_cube
#print axioms quadratic
end FermatEdges
