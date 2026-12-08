import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Defs

namespace FermatLineCriticalValues

/-- At a critical point with slope ratio u, its Fermat value plus one is
the reciprocal of the cyclotomic or Kummer critical value. -/
theorem critical_value {K : Type*} [Field K] (n : ℕ) {a b c u y : K}
    (hc : c ≠ 0) (hu : u^n * b = a) (hy : (a*u+b)*y = c) :
    ((u*y)^(n+1) + y^(n+1)) * (b*(a*u+b)^n/c^(n+1)) = 1 := by
  have hsum : ((u*y)^(n+1) + y^(n+1)) * b = (a*u+b)*y^(n+1) := by
    rw [mul_pow, pow_succ u]
    rw [← hu]
    ring
  field_simp
  calc
    _ = (((u*y)^(n+1) + y^(n+1)) * b) * (a*u+b)^n := by ring
    _ = (a*u+b)^(n+1) * y^(n+1) := by rw [hsum, pow_succ (a*u+b)]; ring
    _ = c^(n+1) := by rw [← mul_pow, hy]

/-- Radical weight in simple prime divisors from total and distinct weights. -/
theorem simple_mass {J R M H err : ℚ} (hsimple : 2*R-M ≤ J)
    (hrad : (4/5)*H-err ≤ R) (hmass : M ≤ H+err) :
    (3/5)*H-3*err ≤ J := by linarith

#print axioms critical_value
#print axioms simple_mass

end FermatLineCriticalValues
