import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FermatConic

/-- The numerator of the tangent logarithmic derivative of (x/y)^n/(A/B).
Here A,B are the first partials, and H,I,J the second partials. -/
theorem logarithmic_derivative {K : Type*} [Field K] (n x y A B H I J : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) :
    x*y*A*B * (n*(B/x+A/y) - (B*H-A*I)/A + (B*I-A*J)/B) =
      n*(y*B+x*A)*A*B-x*y*(B^2*H-2*A*B*I+A^2*J) := by
  field_simp
  ring

/-- Tangential derivative of the Fermat power sum, after division by p. -/
theorem power_sum_derivative {K : Type*} [Field K] (n : ℕ) (x y A B : K)
    (hy : y ≠ 0) (hA : A ≠ 0) :
    x^n*B-y^n*A = y^n*A*((x/y)^n*B/A-1) := by
  rw [div_pow]
  field_simp

/-- Height factorization at a critical point. -/
theorem critical_power_sum {K : Type*} [Field K] (n : ℕ) (x y r : K)
    (hu : x^n = y^n*r) : x^(n+1)+y^(n+1) = y^n*(x*r+y) := by
  rw [pow_succ, pow_succ, hu]
  ring

/-- Weight of simple primes from the distinct and multiplicity-weighted counts.
The finite set consists of the good primes with positive valuation. -/
theorem simple_prime_weight {ι : Type*} (primes : Finset ι) (weight : ι → ℚ)
    (ord : ι → ℕ) (hw : ∀ i ∈ primes, 0 ≤ weight i)
    (ho : ∀ i ∈ primes, 0 < ord i) :
    2 * ∑ i ∈ primes, weight i - ∑ i ∈ primes, (ord i : ℚ) * weight i ≤
      ∑ i ∈ primes, (if ord i = 1 then weight i else 0) := by
  have hp : ∀ i ∈ primes, 2 * weight i - (ord i : ℚ) * weight i ≤
      (if ord i = 1 then weight i else 0) := by
    intro i hi
    by_cases h : ord i = 1
    · simp [h]
      linarith
    · have htwo : 2 ≤ ord i := by have := ho i hi; omega
      have hq : (2 : ℚ) ≤ ord i := by exact_mod_cast htwo
      simpa [h] using sub_nonpos.mpr (mul_le_mul_of_nonneg_right hq (hw i hi))
  simpa only [Finset.sum_sub_distrib, two_mul, Finset.sum_add_distrib] using Finset.sum_le_sum hp

theorem mass_gap :
    (1 / 2 : ℚ) < (2 / (1 + 1/9) - 1) / (1 + 1/9) := by norm_num

#print axioms logarithmic_derivative
#print axioms power_sum_derivative
#print axioms critical_power_sum
#print axioms simple_prime_weight
#print axioms mass_gap

end FermatConic

namespace ConicMahler

/-- The four pairwise products of the two pairs of quadratic roots.
The coefficients are symmetric separately in each pair. -/
theorem product_eliminant {R : Type*} [CommRing R] (t u v w z : R) :
    (t-u*w)*(t-u*z)*(t-v*w)*(t-v*z) =
      t^4 - (u+v)*(w+z)*t^3 +
      ((u+v)^2*(w*z) + (u*v)*(w+z)^2 - 2*u*v*w*z)*t^2 -
      (u+v)*(w+z)*(u*v)*(w*z)*t + (u*v)^2*(w*z)^2 := by
  ring

#print axioms product_eliminant
end ConicMahler
