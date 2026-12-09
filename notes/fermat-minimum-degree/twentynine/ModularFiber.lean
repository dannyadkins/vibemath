import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Ring.GeomSum

namespace FermatModularFiber

theorem pair_sum_product {R : Type*} [CommRing R] (x y z : R) :
    (x + y) * (y + z) * (z + x) =
      (x + y + z) * (x*y + y*z + z*x) - x*y*z := by ring

/-- Discriminant of the trace-zero cubic of powered coordinates. -/
theorem powered_discriminant {R : Type*} [CommRing R] (a b c : R)
    (h : a + b + c = 0) :
    ((a-b)*(b-c)*(c-a))^2 =
      -4*(a*b+b*c+c*a)^3 - 27*(a*b*c)^2 := by
  have hc : c = -(a+b) := (eq_neg_of_add_eq_zero_left ((add_comm c (a+b)).trans h))
  rw [hc]
  ring

/-- Removing the full denominator leaves a single cube class. -/
theorem numerator_cube {K : Type*} [Field K] (u v c S : K) (p : ℕ)
    (_hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) :
    (-S^3 / ((c / (u*v))^p)^2) * (u*c^2)^p =
      -(v^p)^2 * (u^p*S)^3 := by
  simp only [div_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 p]
  field_simp
  ring

/-- A torsion unit of order prime to the residue characteristic is
determined by its reduction if the latter is one. -/
theorem torsion_lift_one {R k : Type*} [CommRing R] [IsDomain R] [Field k]
    (res : R →+* k) {x : R} {m : ℕ} (order : x^m = 1)
    (digit : res x = 1) (primeToResidue : (m : k) ≠ 0) : x = 1 := by
  by_contra hx
  have hprod := geom_sum_mul x m
  rw [order, sub_self] at hprod
  have hsum := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hx)
  have reduced := congrArg res hsum
  simp [digit] at reduced
  exact primeToResidue reduced

end FermatModularFiber

#print axioms FermatModularFiber.torsion_lift_one
#print axioms FermatModularFiber.pair_sum_product
#print axioms FermatModularFiber.powered_discriminant
#print axioms FermatModularFiber.numerator_cube
