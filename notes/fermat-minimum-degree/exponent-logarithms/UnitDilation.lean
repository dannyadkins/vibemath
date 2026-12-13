import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Matrix Finset

namespace FermatUnitDilation

variable {K : Type*} [Field K]

/-- Two triangularly related column systems obtained before and after
    differentiation. Invertibility forces the claimed primitives. -/
theorem primitives {q : ℕ} (M T : Matrix (Fin q) (Fin q) K)
    (b y h dy : Fin q → K) (hm : M.det ≠ 0)
    (next : ∀ j, b j + ∑ i, y i * T j i = 0)
    (diff : ∀ j, b j - (∑ i, h i * M j i) +
          (∑ i, dy i * M j i) + (∑ i, y i * T j i) = 0) :
    dy = h := by
  have z : dy - h = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hm
    ext j
    simp only [mulVec, dotProduct, Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.zero_apply]
    have e := diff j
    rw [show (∑ i, dy i * M j i) = ∑ i, M j i * dy i by
      apply Finset.sum_congr rfl; intros; ring,
      show (∑ i, h i * M j i) = ∑ i, M j i * h i by
      apply Finset.sum_congr rfl; intros; ring] at e
    exact sub_eq_zero.mpr (by
      have e' := next j
      linear_combination e - e')
  exact sub_eq_zero.mp z

/-- Each root of unity gives an independent residue obstruction. -/
theorem residues {ι : Type*} (c : ι → K) (n : K) (hn : n ≠ 0)
    (h : ∀ i, -n * c i = 0) : c = 0 := by
  funext i
  exact (mul_eq_zero.mp (h i)).resolve_left (neg_ne_zero.mpr hn)

theorem invariant (a b w x : K) (h : 1-x ≠ 0)
    (ha : (1-x)*a+x*w = 0) (hb : (1-x)*b+x*w = 0) : a = b := by
  exact mul_left_cancel₀ h (add_right_cancel (ha.trans hb.symm))

theorem pair (x : K) :
    (x^2-x+1)*(x^2-1)*(x^3-1) = (x^6-1)*(x-1) := by ring

theorem restore (m n a b c : K) (hn : n ≠ 0)
    (h : -n*m = c*(n*a*b+n-n*a-n*b)) :
    m = -c*(a-1)*(b-1) := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr hn)
  rw [h]
  ring

theorem degreeBudget (q n e d p : ℕ) (l : q ≤ n) (hd : d = (n+1)*e+n)
    (bound : n*(n+1)*(2*((n+1)*e+n)+n^2) < 2*p) :
    n*((q+1)*(2*d+q*n)) < 2*p := by
  subst d
  rw [← mul_assoc]
  refine lt_of_le_of_lt ?_ bound
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul_left n (Nat.add_le_add_right l 1)
  · rw [sq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right n l) _

theorem initialSegment (p R e : ℕ) (small : 2*e ≤ R*(R-1))
    (lo : 2 ≤ R) (bound : 2*R^2 ≤ p) : 4*e+3 < p := by
  have h : R*(R-1)+R=R^2 := by
    rw [Nat.mul_sub, Nat.mul_one, sq]
    exact Nat.sub_add_cancel (by nlinarith)
  omega

theorem exampleBound : 2*3*(2*(3*489+2)+2^2) < 2*10009 := by decide

#print axioms primitives
#print axioms degreeBudget
end FermatUnitDilation
