import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Permutation returns and the global determinant bookkeeping.
The group product is time ordered and does not assume commutativity.
-/
namespace Uniformity.Sieve
open Finset

section Turns
variable {G : Type*} [Group G]

def path (f : ℕ → G) : ℕ → G
  | 0 => 1
  | k+1 => f k * path f k

/-- Split an ordered product after the first a arrows. -/
theorem path_split (f : ℕ → G) (a b : ℕ) :
    path f (a+b) = path (fun i => f (a+i)) b * path f a := by
  induction b with
  | zero => simp [path]
  | succ b ih =>
    rw [← Nat.add_assoc, path, ih, path, mul_assoc]

/-- If a block closes in c steps, a slot returning after j circuits
sees the same product raised to j, even in a noncommutative group. -/
theorem repeated_turn (f : ℕ → G) (c : ℕ) (h : ∀ k, f (c+k) = f k) (j : ℕ) :
    path f (c*j) = (path f c)^j := by
  induction j with
  | zero => simp [path]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_comm, path_split f c (c*j), funext h, ih, pow_succ]

/-- Fixing every random factor except one leaves a uniform element before
taking the power. The test after powering need not be uniform. -/
theorem circuit_fraction [Fintype G] (a b : G) (j : ℕ)
    (P : G → Prop) [DecidablePred P] :
    #{x : G | P ((a*x*b)^j)} = #{x : G | P (x^j)} := by
  classical
  apply card_bij' (fun x _ => a*x*b) (fun y _ => a⁻¹*(y*b⁻¹))
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hy).2⟩
  · intro x _
    simp
  · intro y _
    simp
end Turns

/-- The weight of primes missing over half the rows is charged to the
individual bad-reduction budgets. Rows can omit different primes. -/
theorem missing_rows {P I : Type*} [Fintype P] [Fintype I] [Nonempty I] [DecidableEq I]
    (w : P → ℚ) (bad : P → Finset I) (B : ℚ)
    (hw : ∀ p, 0 ≤ w p)
    (loss : ∀ i, (∑ p : P, if i ∈ bad p then w p else 0) ≤ B) :
    (∑ p : P, if Fintype.card I ≤ 2 * #(bad p) then w p else 0) ≤ 2*B := by
  have hp : (0:ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sum]
  calc
    _ ≤ ∑ p : P, 2 * (∑ i : I, if i ∈ bad p then w p else 0) := by
      apply sum_le_sum
      intro p _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
      split
      · rename_i h
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hw p)
      · rw [mul_zero]
        have h := hw p
        positivity
    _ = 2 * (∑ i : I, ∑ p : P, if i ∈ bad p then w p else 0) := by
      rw [← mul_sum, sum_comm]
    _ ≤ 2 * (∑ _i : I, B) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum (fun i _ => loss i)
    _ = _ := by simp [mul_left_comm]

/-- Global size versus divisibility once the smooth-class valuations
have been summed. -/
theorem determinant_conflict (t m L c s loss H : ℚ)
    (ht : 0 < t) (hm : 0 < m)
    (h : H ≤ 2*t*m*L)
    (v : c*(t*m)*(s-loss) ≤ H)
    (hs : 2*L < c*(s-loss)) : False := by
  have hh := mul_lt_mul_of_pos_left hs (mul_pos ht hm)
  linarith

/-- Impact of a common denominator on a rational Frobenius value after
clearing it. -/
theorem integer_switch (z p : ℤ) (h : p ∣ z) (small : |z| < p) : z = 0 := by
  by_contra hn
  exact (not_le.mpr small) (Int.le_of_dvd (abs_pos.mpr hn) (by simpa using h : p ∣ |z|))

/-- A second moment bounds the mass of slots with no successful test. -/
theorem missing_class {T : Type*} [Fintype T] (w count : T → ℚ)
    (hw : ∀ t, 0 ≤ w t) (a bound : ℚ)
    (var : (∑ t : T, w t * (count t - a)^2) ≤ bound) :
    (∑ t : T, if count t = 0 then w t else 0) * a^2 ≤ bound := by
  rw [sum_mul]
  apply le_trans _ var
  apply sum_le_sum
  intro t _
  split
  · rename_i h
    simp [h]
  · rw [zero_mul]
    exact mul_nonneg (hw t) (sq_nonneg _)

end Uniformity.Sieve

#print axioms Uniformity.Sieve.path_split
#print axioms Uniformity.Sieve.repeated_turn
#print axioms Uniformity.Sieve.circuit_fraction
#print axioms Uniformity.Sieve.missing_rows
#print axioms Uniformity.Sieve.determinant_conflict
#print axioms Uniformity.Sieve.integer_switch
#print axioms Uniformity.Sieve.missing_class
