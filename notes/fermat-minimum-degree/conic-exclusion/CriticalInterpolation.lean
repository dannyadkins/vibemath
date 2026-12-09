import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace FermatCriticalInterpolation
open Polynomial

/-- When the low-degree coefficient blocks do not overlap, specializing
the second variable to X^n preserves every coefficient of every block. -/
theorem separated_coeff {R : Type*} [Semiring R]
    (S : Finset ℕ) (F : ℕ → R[X]) (n j k : ℕ) (hj : j ∈ S) (hk : k<n)
    (width : ∀ i ∈ S, (F i).natDegree<n) :
    (∑ i ∈ S, F i*X^(i*n)).coeff (k+j*n)=(F j).coeff k := by
  classical
  rw [finsetSum_coeff,Finset.sum_eq_single j,coeff_mul_X_pow]
  · intro i hi hne
    rw [coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hne with h|h
    · have gap := Nat.mul_le_mul_right n (show i+1≤j by omega)
      rw [Nat.add_mul,Nat.one_mul] at gap
      rw [ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by have hdeg := width i hi; omega)
    · have gap := Nat.mul_le_mul_right n (show j+1≤i by omega)
      rw [Nat.add_mul,Nat.one_mul] at gap
      rw [ite_eq_right (by omega)]
  · exact fun h => (h hj).elim

/-- The explicit loss in the asymmetric interpolation box. Heights and
logarithms are real. The determinant bound is stated before division by J. -/
theorem rectangular_budget {r s I I' J N M T Y err : ℝ}
    (hr : 1≤r) (hs : 1≤s) (hJ : 0≤J) (hM : 0≤M)
    (lower : N-r-1≤r*I+s*J) (upper : r*I≤N)
    (det : (I-s+1)*(J-r+1)*M≤I'*T+J*Y+err) :
    N*J*M ≤ r*J*Y+r*I'*T+r*err+(s*J^2+(r*s+1)*J+(r-1)*N)*M := by
  have box : N*J ≤ r*((I-s+1)*(J-r+1))+s*J^2+(r*s+1)*J+(r-1)*N := by
    nlinarith only [mul_le_mul_of_nonneg_right lower hJ,
      mul_le_mul_of_nonneg_right upper (by linarith : 0≤r-1),
      mul_nonneg (by linarith : 0≤r) (mul_nonneg (by linarith : 0≤s-1) (by linarith : 0≤r-1)),
      upper, hr, hs, hJ]
  nlinarith only [mul_le_mul_of_nonneg_right box hM,
    mul_le_mul_of_nonneg_left det (by linarith : 0≤r)]

#print axioms separated_coeff
#print axioms rectangular_budget
end FermatCriticalInterpolation
