import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatPeriodRegulator
variable {K : Type*} [Field K]

/-- The Frobenius determinant after a linear substitution. -/
theorem frobenius (a b c e x y X Y : K) :
    (a*X+c*Y)*(b*x+e*y) - (a*x+c*y)*(b*X+e*Y) =
      (a*e-b*c)*(X*y-x*Y) := by ring

/-- The complementary factorization for a singular pair of rays.
    Here D(t) = 2 - t - 1/t. -/
theorem difference (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    ((2-x-1/x)-(2-y-1/y))^2 =
      (2-x*y-1/(x*y))*(2-x/y-1/(x/y)) := by
  field_simp
  ring

/-- Formal duplication and differential equations for the even
    Bernoulli series give the factor used for a dropped pair. -/
theorem duplicate (a b c t : K) (dup : a*b = a^2+t)
    (der : c = a-a^2+t) : a*(2*a-b) = a-c := by
  linear_combination der - dup

/-- A normalized unit of valuation one supplies the last endpoint
    of the convolution by integration by parts. -/
theorem endpoint (g j t L M : K) (hj : j ≠ 0) (ht : t ≠ 0)
    (h : t = g+j) : (M-L)*(1/t-1/j) = g/(j*t)*(L-M) := by
  field_simp
  rw [h]
  ring

/-- Normalized with b = (B_s/s)(B_r/r) and u = r!s! C_rs / 4,
    the long-convolution term cancels all other occurrences of b. -/
theorem cancel (r s n m b u : K) (two : (2:K) ≠ 0)
    (hm : m-1 ≠ 0) (hs : r+s = m-1) (hn : m+n=1) :
    r*b + n*((m/2-r)*b + m*(u - (s-r)/(2*(m-1))*b)) = n*m*u := by
  have h₁ : s = m-1-r := by linear_combination hs
  have h₂ : n = 1-m := by linear_combination hn
  rw [h₁, h₂]
  field_simp
  ring

#print axioms frobenius
#print axioms difference
#print axioms duplicate
#print axioms endpoint
#print axioms cancel
end FermatPeriodRegulator
