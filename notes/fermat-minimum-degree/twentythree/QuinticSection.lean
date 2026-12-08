import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Fermat23

theorem factor_section {R : Type*} [CommRing R] (v : R) :
    v^13 + (v^2-1)^4 - v^4*(v^2-1) =
    (v^5+v^3-v^2-v+1)*(v^8-v^6+v^5+2*v^4-2*v^3-2*v^2+v+1) := by
  ring

theorem gives_quartic {K : Type*} [Field K] {v : K} (hv : v ≠ 0)
    (hf : v^5 + v^3 - v^2 - v + 1 = 0) :
    (v-v⁻¹)^4 - (v-v⁻¹)*v + v^9 = 0 := by
  have h := factor_section v
  rw [hf, zero_mul] at h
  field_simp
  linear_combination h

theorem gives_quotient {K : Type*} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u^4 - u*v + v^9 = 0) :
    v^23 = (u^3/v) * (1-u^3/v)^3 := by
  have eq : 1 - u^3/v = v^8/u := by
    field_simp
    linear_combination -h
  rw [eq]
  field_simp

#print axioms factor_section
#print axioms gives_quartic
#print axioms gives_quotient
end Fermat23
