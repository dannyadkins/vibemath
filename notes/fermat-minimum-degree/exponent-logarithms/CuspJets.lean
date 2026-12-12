import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith

namespace FermatCuspJets
open Polynomial Matrix
variable {K : Type*} [Field K]

theorem stepanov (p N : ℕ) (large : 442 ≤ p) (h : 53*N ≤ 17*p+47) :
    3*N+14 ≤ p := by omega

theorem range (p r d j : ℕ) (hp : 17 ≤ p) (mass : 3*d ≤ p+4)
    (k : 2*d ≤ r+1) (hj : j+3 ≤ 2*d) :
    j+1 < r ∧ 2 ≤ p-2-j ∧ 2*d < p ∧
    d-1 + (j-3) < p-2 := by omega

theorem interpolation (p r N l : ℕ)
    (depth : p-1-N < r) (pos : 1 ≤ r) (steps : l+2 ≤ N) :
    p-3-l < r*(N-1-l) := by
  have h : 1 ≤ N-1-l := by omega
  have hl := Nat.mul_le_mul_right (N-1-l-1) pos
  have he : r*(N-1-l) = r*(N-1-l-1)+r := by
    rw [← Nat.mul_succ, show (N-1-l-1).succ = N-1-l by omega]
  omega

theorem distinct {a b : ℕ} (nz : (a:K) ≠ -(b:K)) (ne : (a:K) ≠ (b:K)) :
    ((a:K)^2)⁻¹ ≠ ((b:K)^2)⁻¹ := by
  intro h
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (inv_injective h)).elim ne nz

/-- Polynomial rows with invertible constant matrix have trivial kernel.
We use the coefficients in increasing order. -/
theorem local_rows {d : ℕ} (A : Fin d → Fin d → K[X]) (F : Fin d → K[X])
    (x : Fin d → K) (inj : Function.Injective x)
    (const : ∀ i j, (A i j).coeff 0 = x i ^ j.val)
    (ids : ∀ j, ∑ i, A i j * F i = 0) : F = 0 := by
  suffices aux : ∀ k, (fun i => (F i).coeff k) = 0 by
    funext i
    ext k
    simpa using congrFun (aux k) i
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply Matrix.eq_zero_of_vecMul_eq_zero
      (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
    ext j
    have e := congrArg (fun Q : K[X] => Q.coeff k) (ids j)
    simp only [finsetSum_coeff, coeff_zero] at e
    change ∑ i, (F i).coeff k * x i ^ j.val = 0
    rw [← e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul, Finset.sum_eq_single_of_mem (0,k) (by simp)]
    · rw [mul_comm, const]
    · intro b hb ne
      have h := Finset.mem_antidiagonal.mp hb
      have lt : b.2 < k := by
        by_contra hn
        exact ne (Prod.ext (by simp; omega) (by simp; omega))
      rw [show (F i).coeff b.2 = 0 from congrFun (ih b.2 lt) i, mul_zero]

/-- Only the evaluation equations at the permitted quotient parameters
are needed. This theorem includes the passage to polynomial identities. -/
theorem sampled {d : ℕ} (A : Fin d → Fin d → K[X]) (F : Fin d → K[X])
    (x : Fin d → K) (inj : Function.Injective x)
    (const : ∀ i j, (A i j).coeff 0 = x i ^ j.val)
    (s : Finset K) (size : 0 < s.card)
    (degree : ∀ i j, (A i j).natDegree + (F i).natDegree < s.card)
    (van : ∀ j, ∀ u ∈ s, ∑ i, (A i j).eval u * (F i).eval u = 0) :
    F = 0 := by
  apply local_rows A F x inj const
  intro j
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ s
  · intro u hu
    simpa only [eval_finsetSum, eval_mul] using van j u hu
  · have h : (∑ i, A i j * F i).natDegree ≤ s.card-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      have := degree i j
      exact (natDegree_mul_le).trans (by omega)
    omega

#print axioms stepanov
#print axioms range
#print axioms interpolation
#print axioms distinct
#print axioms local_rows
#print axioms sampled
end FermatCuspJets
