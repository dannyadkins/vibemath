import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatNineteen

def quartic {R : Type*} [CommRing R] (a b c : R) : R :=
  a^3*c - 2*a^2*b*c + 3*a^2*c^2 + a*b^3 - 2*a*b^2*c - 4*a*b*c^2 - 2*a*c^3 + b^4
        + 2*b^3*c + 2*b^2*c^2 + c^4

/-- The identities of the three canonical forms descend the Fermat curve to the quartic. -/
theorem canonical_image {R : Type*} [CommRing R] (x y z : R)
    (h : x^19 + y^19 + z^19 = 0) :
    quartic
      (x^10*z^6 + x^6*y^10 + y^6*z^10)
      (x^13*y^2*z + x^2*y*z^13 + x*y^13*z^2)
      (x^8*y^5*z^3 + x^5*y^3*z^8 + x^3*y^8*z^5)
      = 0 := by
  unfold quartic
  linear_combination (x^33*y^8*z^4 + x^30*y^6*z^9 + 2*x^28*y^11*z^6 + x^26*y^16*z^3 + 4*x^23*y^14*z^8
        + 2*x^21*y^19*z^5 - x^20*y^12*z^13 + 2*x^19*y^5*z^21 + x^18*y^17*z^10
        + x^17*y^10*z^18 + x^16*y^3*z^26 - 6*x^15*y^15*z^15 + 4*x^14*y^8*z^23
        - x^13*y^20*z^12 - x^12*y^13*z^20 + 2*x^11*y^6*z^28 + x^10*y^18*z^17 + x^9*y^30*z^6
        + 4*x^8*y^23*z^14 + x^8*y^4*z^33 + 2*x^6*y^28*z^11 + x^6*y^9*z^30 + 2*x^5*y^21*z^19
        + x^4*y^33*z^8 + x^3*y^26*z^16) * h

theorem fiber_factorization {R : Type*} [CommRing R] (u : R) :
    (1+u)^2 + u^5 - u^2*(1+u)^5 =
      -(u^2+u+1)^2 * (u^3+3*u^2-1) := by ring

/-- The tangent on the Hermitian cover has contact at least 512. -/
theorem hermitian_expansion {K : Type*} [CommSemiring K] [CharP K 2] (x a t : K) :
    (x+t*a)^513 = x^513 + t*x^512*a + t^512*a^512*x + t^513*a^513 := by
  have hf : (x+t*a)^512 = x^512+(t*a)^512 :=
    add_pow_char_pow x (t*a) 2 9
  rw [show (x+t*a)^513 = (x+t*a)^512*(x+t*a) from pow_succ _ 512, hf, mul_pow]
  ring

/-- The quadratic residual divisor gives both conjugate cubic local centers. -/
theorem quadratic_section {R : Type*} [CommRing R] (a b : R) :
    quartic a b (-a-b) = (a+b)^2*(5*a^2+3*a*b+2*b^2) := by
  unfold quartic
  ring

theorem degree_twelve_section {R : Type*} [CommRing R] (x : R) :
    (1+x)^19-x^19-1 = 19*x*(x+1)*(x^2+x+1)^2*
    (x^12 + 6*x^11 + 28*x^10 + 85*x^9 + 184*x^8 + 292*x^7 + 341*x^6 +
     292*x^5 + 184*x^4 + 85*x^3 + 28*x^2 + 6*x + 1) := by ring

end FermatNineteen
#print axioms FermatNineteen.canonical_image
#print axioms FermatNineteen.fiber_factorization
#print axioms FermatNineteen.hermitian_expansion
#print axioms FermatNineteen.quadratic_section
#print axioms FermatNineteen.degree_twelve_section
