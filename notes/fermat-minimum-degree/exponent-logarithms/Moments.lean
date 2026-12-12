import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatMoments
open Polynomial
variable {K : Type*} [Field K]

/-- The orbit polynomial after replacing T by exp(h) and dividing by T³. -/
theorem orbit (T u t : K) (h : T*u = 1) :
    (T^2-T+1)^3-t*T^2*(T-1)^2 =
    T^3*((1+(T+u-2))^3-t*(T+u-2)) := by
  have e : T*(T+u-2)=(T-1)^2 := by linear_combination h
  have f : T*(1+(T+u-2))=T^2-T+1 := by linear_combination h
  linear_combination -((T^2-T+1)^2 + (T^2-T+1)*(T*(1+(T+u-2))) +
    (T*(1+(T+u-2)))^2)*f + t*T^2*e

/-- The finite convolution with an odd kernel is skew-adjoint. -/
theorem skew {G : Type*} [Fintype G] [AddCommGroup G]
    (w f r : G → K) (h : ∀ a, w (-a) = -w a) :
    ∑ k, f k * (∑ j, w (j-k) * r j) =
    -(∑ j, r j * (∑ k, w (k-j) * f k)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← neg_sub k j, h]
  ring

/-- Cancellation of the common third moment in a pair of summands. -/
theorem paired (a b c d x y t : K) (flip : c + d = 1) :
    a*c*(b*t-y) + b*d*(a*t-x) - a*b*t = -(a*c*y+b*d*x) := by
  linear_combination a*b*t*flip

/-- Once the constant terms have been removed, the s-th weight is
a nonzero scalar times t times a monic polynomial of degree s-1. -/
theorem recovery {n : ℕ} (t m b : Fin n → K) (f : Fin n → K[X])
    (distinct : Function.Injective t) (nonzero : ∀ i, t i ≠ 0)
    (degree : ∀ i, (f i).natDegree = i) (monic : ∀ i, (f i).Monic)
    (same : ∀ j, (∑ i, m i * (t i * (f j).eval (t i))) =
                  ∑ i, b i * (t i * (f j).eval (t i))) :
    m = b := by
  let A : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => (f j).eval (t i)
  have det : A.det ≠ 0 := by
    change (Matrix.of (fun i j => (f j).eval (t i))).det ≠ 0
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde t f degree monic]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr distinct
  have van : (fun i => (m i - b i)*t i) = 0 := by
    apply Matrix.eq_zero_of_vecMul_eq_zero det
    ext j
    simpa only [Matrix.vecMul, dotProduct, A, Matrix.of_apply, Pi.zero_apply,
      mul_assoc, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using same j
  ext i
  have h : (m i - b i)*t i = 0 := congrFun van i
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (nonzero i))

#print axioms orbit
#print axioms skew
#print axioms paired
#print axioms recovery
end FermatMoments
