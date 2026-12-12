import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatNested
open Polynomial
variable {K : Type*} [Field K]

/-- A polynomial sequence with period three is invisible on the allowed roots. -/
theorem remove_holes (x y z : K) (h : x = y*z) (hy : y ≠ 0) :
    x = 0 ↔ z = 0 := by rw [h, mul_eq_zero]; simp [hy]

theorem direct (s k t j : ℤ)
    (off : (s+t-k)%3=0) (pos : j=s+k ∨ j=s+k+3) :
    (1+t-j)%3 = (1-2*s)%3 := by omega

theorem reflected (p s k t j : ℤ)
    (off : (s+t-k)%3=0) (pos : j=p-t-s-k ∨ j=p-t-s-k+3) :
    (1+t-j)%3 = (1+2*s-p)%3 := by omega

/-- A parity projection never loses both members of an input pair. -/
theorem parity (u v c : K) (hc : c ≠ 0) (two : (2:K) ≠ 0)
    (plus : u + c*v = 0) (minus : u - c*v = 0) :
    u = 0 ∧ v = 0 := by
  have a : 2*u = 0 := by linear_combination plus + minus
  have b : 2*(c*v) = 0 := by linear_combination plus - minus
  exact ⟨(mul_eq_zero.mp a).resolve_left two,
    (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left two)).resolve_left hc⟩

theorem budget (p g A B C h a i : ℕ)
    (hp : p=2*g+1) (big : A>g) (cost : A+B+C+2*h≤p-6)
    (lo : p≥29) (bound : a+i ≤ A) :
    6 ≤ p-A ∧ p-A ≤ g ∧ B+6 ≤ p-A ∧ C+6 ≤ p-A ∧ 2*h+6 ≤ p-A ∧
    a+i ≤ A := by omega

/-- Multiplying the cleared series by the remaining power of 1-Z
makes the target coefficient vanish. Here n is the pole order, G
is the cleared numerator, and j is the first tested position. -/
theorem difference (G : K[X]) (l n j : ℕ)
    (degree : G.natDegree < n+j) (clear : n ≤ l) :
    (G*(1-X)^(l-n)).coeff (l+j) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have a : (1-X : K[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have b : ((1-X : K[X])^(l-n)).natDegree ≤ l-n := by
    refine natDegree_pow_le.trans ?_
    exact (Nat.mul_le_mul_left (l-n) a).trans (by simp)
  exact natDegree_mul_le.trans_lt (by omega)

/-- Independence on each prefix follows from the pivot levels.
Columns only have to vanish before their own pivot. -/
theorem prefixes {I : Type*} [Fintype I] (M : I → ℕ → K) (level cost : ℕ → ℕ)
    (pivot : I → ℕ) (active : I → ℕ)
    (distinct : Function.Injective pivot)
    (start : ∀ i j, j < pivot i → M i j = 0)
    (nonzero : ∀ i, M i (pivot i) ≠ 0)
    (cap : ∀ i, level (pivot i) ≤ cost (active i))
    (k : ℕ) (x : I → K) (supp : ∀ i, x i ≠ 0 → cost (active i) ≤ k)
    (rel : ∀ j, level j ≤ k → ∑ i, x i * M i j = 0) : ∀ i, x i = 0 := by
  classical
  have prove (n : ℕ) : ∀ i, pivot i = n → x i = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      by_contra hx
      have eq := rel (pivot i) ((cap i).trans (supp i hx))
      rw [Finset.sum_eq_single i] at eq
      · exact mul_ne_zero hx (nonzero i) eq
      · intro a _ ne
        rcases lt_or_gt_of_ne (distinct.ne ne) with lt|gt
        · rw [ih (pivot a) (lt.trans_eq hi) a rfl,zero_mul]
        · rw [start a _ gt,mul_zero]
      · simp
  exact fun i => prove _ i rfl

#print axioms remove_holes
#print axioms direct
#print axioms reflected
#print axioms parity
#print axioms budget
#print axioms difference
#print axioms prefixes
end FermatNested
