import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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

/-- At a critical point the open-locus numerator detects the determinant
of the polynomial system consisting of the curve and critical equation.
Here x*L and y*M stand for x^n and y^n. -/
theorem critical_jacobian {R : Type*} [CommRing R]
    (n x y A B H I J L M : R) (h : x*L*B = y*M*A) :
    x*y*A*B*(B*(n*L*B+x*L*I-y*M*H) - A*(x*L*J-n*M*A-y*M*I)) =
      x*L*B*(n*(x*A+y*B)*A*B-x*y*(B^2*H-2*A*B*I+A^2*J)) := by
  linear_combination -(B*x*(A^2*n+A*I*y-B*H*y))*h

/-- The second coefficient of the Fermat section in the smooth chart is
nonzero whenever the critical-system Jacobian is a unit (away from 2p).
The linear and quadratic chart coefficients are l and v. -/
theorem chart_second_coefficient {K : Type*} [Field K]
    (n L M X Y A B H I J l v : K) (hb : B ≠ 0)
    (hc : X*B = Y*A) (hl : A+B*l = 0) (hv : 2*B*v+H+2*I*l+J*l^2=0) :
    B^2*(n*(L+M*l^2)+2*Y*v) =
      B*(n*L*B+X*I-Y*H) - A*(X*J-n*M*A-Y*I) := by
  have ha : A = -B*l := by linear_combination hl
  have hx : X = -Y*l := by
    apply mul_right_cancel₀ hb
    linear_combination hc + Y*hl
  have hh : H = -2*B*v-2*I*l-J*l^2 := by linear_combination hv
  rw [ha, hx, hh]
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
#print axioms critical_jacobian
#print axioms chart_second_coefficient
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
/-- The six possible exponents in a polynomial of total degree at most two. -/
def conicSupport : List (ℕ × ℕ) := [(0,0), (0,1), (0,2), (1,0), (1,1), (2,0)]

def oppositePairs (a b : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  conicSupport.flatMap fun x => (conicSupport.filter fun y =>
    3*x.1+x.2 < 3*y.1+y.2 && x.1+y.1 == a && x.2+y.2 == b).map (x, ·)

theorem conic_centers :
    ((List.range 5).flatMap fun a => ((List.range 5).filter fun b =>
      (oppositePairs a b).length ≥ 2).map (a, ·)) = [(1,1), (1,2), (2,1)] := by
  decide

theorem sample_prime : Nat.Prime 17011 := by norm_num

theorem fixed_sample_margin :
    (63:ℚ)/100 < (18/25)*(1-122/1000)-(8/5)/(17011/4) := by norm_num

#print axioms conic_centers
#print axioms sample_prime
#print axioms fixed_sample_margin
end ConicMahler
