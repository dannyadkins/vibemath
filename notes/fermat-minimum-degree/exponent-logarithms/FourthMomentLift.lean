import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatFourthLift

def cost (prime : Bool) (s : ℕ) : ℕ :=
  if prime then s-6 else 2*s-7

def excess (prime : Bool) (s : ℕ) : ℕ :=
  if prime then 0 else s-7

/-- In the fourth moment the prime-field jump occurs at index six. -/
theorem columns (prime : Bool) (s : ℕ) :
    cost prime s ≤ s + excess prime s ∧
    cost prime s + min 7 (2*s) ≤ 2*s ∧
    (if prime then min 6 s - 2 else 2 * min 3 s - 3) ≤ s := by
  cases prime <;> simp only [cost, excess, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem arbitrary_nodes {ι : Type*} (S : Finset ι)
    (r : ι → Bool) (v : ι → ℕ) :
    (∑ i ∈ S, cost (r i) (v i)) ≤ (∑ i ∈ S, v i) +
        ∑ i ∈ S, excess (r i) (v i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ (columns (r i) (v i)).1)

theorem heavy_orbit {ι : Type*} (S : Finset ι) (r : ι → Bool) (v : ι → ℕ)
    (V : Finset ι) (hv : V ⊆ S) (num : 6 ≤ V.card)
    (large : ∀ i ∈ V, 8 ≤ v i) :
    (∑ i ∈ S, excess (r i) (v i)) + 42 ≤ ∑ i ∈ S, v i := by
  have lower : 42 ≤ ∑ i ∈ S, min 7 (v i) := by
    have small : (∑ _i ∈ V, (7:ℕ)) ≤ ∑ i ∈ V, min 7 (v i) := by
      exact Finset.sum_le_sum (fun i hi => by have := large i hi; omega)
    simp only [Finset.sum_const, smul_eq_mul] at small
    exact le_trans (show 42 ≤ ∑ i ∈ V, min 7 (v i) by omega)
      (Finset.sum_le_sum_of_subset hv)
  apply le_trans (Nat.add_le_add_left lower _)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold excess
  split <;> omega

theorem correction (a j p m s : ℕ) (ha : 0<a) (hj : 0<j)
    (hs : s+6 ≤ p) (digit : a+p*j ≤ m+s*j) :
    a+j < m ∧ 7 ≤ m := by
  have e := Nat.mul_le_mul_right j hs
  rw [Nat.add_mul] at e
  omega

theorem next_rows (p d M K a b c : ℕ) (hd : d+6 ≤ p) (sum : d=M+K)
    (pad : a+b+c ≤ 2*K) :
    M + (min a 3-1) + (min b 3-1) + (min c 3-1) < p-2 ∧
    M+2 < p-2 := by omega

theorem moderate (g d M E K gap T : ℕ)
    (deg : d ≤ g+19) (s : M+K=d) (b : gap ≤ K)
    (limit : 2 + d + gap < 2*g-1)
    (mass : E=0 ∨ E+42 ≤ M) (torus : T ≤ M+E) :
    2+(K+gap)+T < 2*g-1 := by omega

theorem cheap_swap (g d M K gap : ℕ)
    (p : 14 ≤ g) (s : M+K=d) (deg : d ≤ g+7)
    (three : 3 ≤ M) (cheap : 3*gap ≤ K) :
    2+K+gap < 2*g-1 := by omega

theorem gaps (A B C : ℕ) (ab : B ≤ A) (bc : C ≤ B) :
    3 * min (A-B) (B-C) ≤ A+B+C := by omega

theorem cusp_bound (A B C : ℕ) :
    (A-3)+(B-3)+(C-3) ≤ A+B+C-3 := by omega

theorem padded (g d M K T : ℕ)
    (s : M+K=d) (deg : d ≤ g+7) (p : 14 ≤ g)
    (saved : T+12 ≤ 2*M) (active : T=0 ∨ T+18 ≤ 2*M) :
    2 + 2*(K-3) + T < 2*g-1 := by omega

/-- R counts nodes in a nonstandard orbit, all of size s. -/
theorem free_orbit (prime : Bool) (s : ℕ) (hs : 0 < s) :
    6 * cost prime s + 12 ≤ 2*(6*s) ∧
    (cost prime s = 0 ∨ 6 * cost prime s + 18 ≤ 2*(6*s)) := by
  unfold cost
  split <;> omega

theorem short_orbit (s : ℕ) (hs : 2 ≤ s) :
    3 * cost true s + 12 ≤ 2*(3*s) ∧
    (cost true s = 0 ∨ 3 * cost true s + 18 ≤ 2*(3*s)) := by
  simp only [cost, ↓reduceIte]
  omega

theorem pair_cost (prime : Bool) (s : ℕ) :
    2*cost prime s ≤ 2*(2*s) ∧
    (cost prime s = 0 ∨ 2*cost prime s + 14 ≤ 2*(2*s)) := by
  unfold cost
  split <;> omega

theorem standard (g h A B C q : ℕ)
    (deg : A+B+C+2*h ≤ g+7)
    (quotient : q+2*g+1+13 = max 1 (A-2) + max 1 (B-2) + max 1 (C-2) + 4*h) :
    q ≤ 3 ∧ (2 ≤ q → A+B+C=0 ∧ q=3) := by omega

/-- At quotient degree three the cubic Taylor coefficient at both
ends forces 33·47=0. -/
theorem cubic {K : Type*} [Field K] (a b : K) (ha : a≠0)
    (left : 40*(a+b)=33*a) (right : 40*(b+a)=33*b) : (33:K)*47=0 := by
  apply (mul_eq_zero.mp (show a*(33*47)=0 by
    linear_combination -7*left + 40*right)).resolve_left ha

#print axioms columns
#print axioms arbitrary_nodes
#print axioms heavy_orbit
#print axioms correction
#print axioms next_rows
#print axioms moderate
#print axioms cheap_swap
#print axioms gaps
#print axioms cusp_bound
#print axioms padded
#print axioms free_orbit
#print axioms short_orbit
#print axioms pair_cost
#print axioms standard
#print axioms cubic
end FermatFourthLift
