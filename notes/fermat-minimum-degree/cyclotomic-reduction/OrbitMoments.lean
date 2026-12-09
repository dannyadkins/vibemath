import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

namespace FermatOrbitMoments

open Matrix Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- A triangular family of monic tests of successive degrees detects all
weights on distinct nodes. The input tests may be rescaled before use. -/
theorem triangular_moments {n : ℕ} (x w : Fin n → K) (h : Function.Injective x)
    (P : Fin n → K[X]) (degrees : ∀ i, (P i).natDegree = i)
    (monic : ∀ i, (P i).Monic)
    (vanish : ∀ j, ∑ i, w i * (P j).eval (x i) = 0) : w = 0 := by
  let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (P j).eval (x i)
  have ha : A.det ≠ 0 := by
    change (Matrix.of fun (i j : Fin n) => (P j).eval (x i)).det ≠ 0
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x P degrees monic]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr h
  exact Matrix.eq_zero_of_vecMul_eq_zero ha (funext vanish)

/-- The Hankel matrix of the first 2d+1 power moments of d weighted nodes is singular. -/
theorem hankel_det_zero {d : ℕ} (x w : Fin d → K) (s : ℕ → K)
    (hs : ∀ j ≤ 2*d, s j = ∑ t, w t * x t ^ j) :
    (Matrix.of (fun (i j : Fin (d+1)) => s (i.val+j.val))).det = 0 := by
  classical
  let A : Matrix (Fin (d+1)) (Fin d) K := Matrix.of fun i t => w t * x t ^ i.val
  let B : Matrix (Fin d) (Fin (d+1)) K := Matrix.of fun t j => x t ^ j.val
  have product : Matrix.of (fun (i j : Fin (d+1)) => s (i.val+j.val)) = A*B := by
    ext i j
    change s (i.val+j.val) = ∑ t, (w t * x t ^ i.val) * x t ^ j.val
    rw [hs _ (by omega)]
    simp only [pow_add, mul_assoc]
  rw [product]
  by_contra hne
  have bound := (Matrix.rank_mul_le_left A B).trans A.rank_le_width
  rw [Matrix.rank_of_det_ne_zero hne, Fintype.card_fin] at bound
  omega

/-- One missing moment cannot have nonzero amplitude if its normalized
power-moment fingerprint has a nonsingular Hankel matrix. -/
theorem single_defect_zero {d : ℕ} (x w : Fin d → K) (s : ℕ → K) (a : K)
    (hs : ∀ j ≤ 2*d, a * s j = ∑ t, w t * x t ^ j)
    (hd : (Matrix.of (fun (i j : Fin (d+1)) => s (i.val+j.val))).det ≠ 0) :
    a = 0 := by
  by_contra ha
  apply hd
  apply hankel_det_zero x (fun t => a⁻¹ * w t)
  intro j hj
  simp only [mul_assoc, ← Finset.mul_sum, ← hs j hj, inv_mul_cancel_left₀ ha]

#print axioms triangular_moments
#print axioms hankel_det_zero
#print axioms single_defect_zero


/-- In the coordinate X = 1 - V, the operator (1 - V)d/dV is -X d/dX.
Successively adding 1,...,r projects onto the constant coefficient in degrees ≤ r. -/
noncomputable def eulerProject (P : K[X]) : ℕ → K[X]
  | 0 => P
  | r + 1 => C (r + 1 : K) * eulerProject P r - X * (eulerProject P r).derivative

theorem eulerProject_coeff (P : K[X]) (r n : ℕ) :
    (eulerProject P r).coeff n = P.coeff n *
      ∏ i ∈ Finset.range r, ((i : K) + 1 - (n : K)) := by
  induction r with
  | zero => simp [eulerProject]
  | succ r ih =>
    rw [eulerProject, coeff_sub, coeff_C_mul, Finset.prod_range_succ]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, ih]
      push_cast
      ring
    | succ n =>
      rw [coeff_X_mul, coeff_derivative, ih]
      push_cast
      ring

theorem eulerProject_eq_constant (P : K[X]) (r : ℕ) (hP : P.natDegree ≤ r) :
    eulerProject P r = C (P.coeff 0 * (r.factorial : K)) := by
  ext n
  rw [eulerProject_coeff]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, coeff_C_zero]
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  | succ n =>
    rw [coeff_C_of_ne_zero (by omega)]
    by_cases hn : n < r
    · apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hn)
      simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 1), zero_mul]

#print axioms eulerProject_eq_constant

end FermatOrbitMoments
