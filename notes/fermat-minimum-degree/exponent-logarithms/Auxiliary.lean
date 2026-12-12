import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatAuxiliary
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Subtracting a tame term after reducing the other index modulo d. -/
theorem residue {G : Type*} [CommGroup G] (x : G) (d b : ℕ)
    (hd : x^d = 1) : x^b = x^(b%d) := by
  conv_lhs => rw [← Nat.mod_add_div b d, pow_add, pow_mul, hd, one_pow, mul_one]

/-- The Steinberg relation for F/G when F and G are monic of equal degree.
The entries are written in additive logarithmic notation. -/
theorem equal_degree (w : V →ₗ[K] V →ₗ[K] K) (F G D : V)
    (hg : w G G = 0) (hs : w (F-G) (D-G) = 0) :
    w F G = w F D - w G D := by
  simp only [map_sub, LinearMap.sub_apply, hg] at hs
  linear_combination -hs

/-- R is the remainder of the product, C the quotient, F the modulus. -/
theorem multiply (w : V →ₗ[K] V →ₗ[K] K) (F C R X Y : V)
    (hs : w (R-X-Y) (C+F-X-Y) = 0) :
    w (X+Y) F - w R F = w (R-X-Y) (C-X-Y) := by
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at hs ⊢
  linear_combination -hs

theorem degree (q g : ℕ) (h : q < g) : 2*((q-1)/2) < g := by omega

/-- A change of index by less than g cannot cancel a unit valuation gap. -/
theorem dominant (x y a b r g : ℚ)
    (h : x+1 ≤ y) (ha : a ≤ g-1) (hb : 0 ≤ b)
    (hr : 0 < r) (hs : r*(g-1) < 1) :
    x+a*r < y+b*r := by
  nlinarith [mul_nonneg hb hr.le, mul_le_mul_of_nonneg_right ha hr.le]

/-- Scalar identity for integration by parts, with d(log T) denoted by v. -/
theorem integral (a b L M u v dL dM : K) :
    (a*u+L)*(b*v+dM) - (b*u+M)*(a*v+dL) =
      (L*dM-M*dL) + (a*dM-b*dL)*u + (a*M-b*L)*v + 2*(b*L-a*M)*v := by
  ring

#print axioms residue
#print axioms equal_degree
#print axioms multiply
#print axioms degree
#print axioms dominant
#print axioms integral
end FermatAuxiliary
