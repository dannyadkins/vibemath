import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

namespace FermatSeventeen

/-- Expansion on a special-fiber tangent line, before summing the three coordinates. -/
theorem tangent_expansion {K : Type*} [CommSemiring K] [CharP K 2] (x a t : K) :
    (x+t*a)^17 = x^17 + t*x^16*a + t^16*a^16*x + t^17*a^17 := by
  have hf : (x+t*a)^16 = x^16+(t*a)^16 := by
    exact add_pow_char_pow x (t*a) 2 4
  rw [show (x+t*a)^17 = (x+t*a)^16*(x+t*a) by ring, hf]
  ring

/-- The quintic provides a divisor on v^17 = t(1-t) by setting t=(1-v²+2v³)/v. -/
theorem quintic_relation {K : Type*} [CommRing K] (v : K) (h : v^5+v^3+1=0) :
    (1-v^2+2*v^3)*(v-1+v^2-2*v^3)=v^19 := by
  apply sub_eq_zero.mp
  calc
    _ = (v^5+v^3+1) * (-v^14+v^12-v^10+v^9+v^8-2*v^7-v^6+3*v^5-4*v^3+2*v^2+v-1) := by ring
    _ = 0 := by rw [h, zero_mul]

theorem line_residual {K : Type*} [CommRing K] (x : K) :
    x^17+(1-x)^17-1 = 17*x*(x-1)*(x^2-x+1)*
    (x^12-6*x^11+26*x^10-75*x^9+156*x^8-240*x^7+277*x^6-240*x^5+
      156*x^4-75*x^3+26*x^2-6*x+1) := by ring

#print axioms tangent_expansion
#print axioms quintic_relation
#print axioms line_residual
end FermatSeventeen
