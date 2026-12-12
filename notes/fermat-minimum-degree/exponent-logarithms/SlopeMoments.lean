import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatSlopeMoments

theorem precision (p i k e : ℕ) (hp : 11 ≤ p) (hi : p ≤ i) (hk : 2 ≤ k)
    (digit : (p-1)*e ≤ i-1) : p-1 < i*k - (p-1)*e := by
  have := Nat.mul_le_mul_left i hk
  omega

theorem fifth (d p : ℕ) (loss : d + 4 ≤ p) : d + 2 < p - 1 := by omega

variable {K : Type*} [Field K]

/-- Newton expansion of the first term involving a change of slope. -/
theorem correction (d a : K) :
    (a-1)*(d-a)*(d-1-a) =
      a^3 - 2*d*a^2 + (d^2 + d - 1)*a - d*(d-1) := by
  ring

/-- At valuation two, only the cubic term in correction survives. -/
theorem newMoment (u v w α β γ h r : K)
    (hu : u = 0) (hv : v = 0) (hw : w = 0) (hr : r ≠ 0)
    (eq : α * u + β * v + γ * w + r * h = 0) : h = 0 := by
  rw [hu, hv, hw, mul_zero, mul_zero, mul_zero, zero_add, zero_add, zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left hr

/-- The negative-index finite sums at a prime-field argument. -/
theorem lower (x : K) (hx : 1-x ≠ 0) :
    x*(1+x)/(1-x)^2 + 3*(x/(1-x)) = 2*x*(2-x)/(1-x)^2 := by
  field_simp
  ring

/-- The last slope condition and the finite dilogarithm at 2
    contradict each other in characteristic greater than five. -/
theorem valuationTwo (x l b : K) (h2 : (2:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (hx : x ≠ 0) (hx1 : 1-x ≠ 0) (hs : 2*x*(2-x)/(1-x)^2 = 0)
    (h : x/(1-x) + 2*l = 0) (hb : 3*l + 2*b = 0)
    (dilog : x = 2 → l^2 + 4*b = 0) : False := by
  have ht : x = 2 := by
    rcases div_eq_zero_iff.mp hs with hz | hz
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero h2 hx))).symm
    · exact (hx1 (sq_eq_zero_iff.mp hz)).elim
  have hl := dilog ht
  rw [ht, show (1:K)-2 = -1 by ring, div_neg, div_one] at h
  have he : l = 1 := by
    apply mul_left_cancel₀ h2
    linear_combination h
  rw [he] at hl hb
  apply h5
  linear_combination 2*hb - hl

/-- Eliminate the two first unknown Taylor coefficients at N = 2.
    The inputs are the constant terms at offsets 1,2 and the linear
    term at offset 2, with denominators cleared. -/
theorem second (d c e : K)
    (first : 2*c = d-1)
    (second : (d-2)*(3*d-1)-12*(d-2)*c+24*e=0)
    (slope : 12*(d-1)*(d-2)*c-24*(2*d-1)*e=0) :
    (d-2)*(d+1)=0 := by
  linear_combination 6*d*(d-2)*first + (2*d-1)*second + slope

theorem rootBound (d N L : ℕ)
    (h : 1 + (N-1) + (N+1+L) ≤ d) (hn : 1 ≤ N) :
    2*N + L < d := by omega

theorem rangeBound (k d N j p : ℕ)
    (hs : k+d+1 = p) (hj : j ≤ N+k)
    (hk : 2 ≤ k) : d+j-1-N < p-1 ∧ d < p-1 := by omega

theorem unseen (N a k : ℕ) (h : k*a ≤ N) :
    (k*a:ℤ)-1 < N := by omega

#print axioms second
#print axioms rootBound
#print axioms rangeBound
#print axioms unseen
#print axioms precision
#print axioms fifth
#print axioms correction
#print axioms newMoment
#print axioms lower
#print axioms valuationTwo
end FermatSlopeMoments
