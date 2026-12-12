import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace FermatBinomialRank

variable {K : Type*} [Field K]

/-- Relation (215) from dependent translates along a chain of divisors. -/
theorem divisorRule {t : ℕ} (F : ℕ → K) (D : ℕ)
    (a : Fin (t+1) → ℕ) (pos : ∀ i, 0 < a i) (mono : StrictMono a)
    (divs : ∀ i, a i ∣ D) (hd : 0 < D)
    (dep : ¬LinearIndependent K (fun i => fun n : ℕ => F (a i * n))) :
    ∃ j : Fin (t+1), ∃ c : Fin (t+1) → K, ∃ b : ℕ,
      0 < b ∧ D = a j * b ∧
      (∀ i, i < j → 0 < a i*b ∧ a i*b < D) ∧
      ∀ n : ℕ, F (D*n) = ∑ i ∈ Finset.Iio j, c i * F (a i*b*n) := by
  classical
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨w, hw, k, hk⟩ := dep
  let s := Finset.univ.filter fun i => w i ≠ 0
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let j := s.max' hs
  have hj : w j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  obtain ⟨b, hb⟩ := divs j
  have bp : 0 < b := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hb
    omega)
  refine ⟨j, fun i => -(w i / w j), b, bp, hb, ?_, ?_⟩
  · intro i hi
    exact ⟨Nat.mul_pos (pos i) bp, hb ▸ Nat.mul_lt_mul_of_pos_right (mono hi) bp⟩
  intro n
  have row := congrFun hw (b*n)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← Nat.mul_assoc] at row
  let g := fun i => w i * F (a i*b*n)
  have trunc : (∑ i ∈ Finset.Iic j, g i) = ∑ i, g i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have z : w i = 0 := by
      by_contra ne
      exact hi (Finset.mem_Iic.mpr (Finset.le_max' s i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)))
    simp [g, z]
  have rel : (∑ i ∈ Finset.Iio j, g i) + g j = 0 := by
    rw [add_comm, ← Finset.sum_insert (show j ∉ Finset.Iio j by simp), Finset.insert_Iio, trunc]
    exact row
  rw [hb]
  apply mul_left_cancel₀ hj
  rw [Finset.mul_sum]
  calc
    w j * F (a j*b*n) = -(∑ i ∈ Finset.Iio j, g i) := by
      rw [add_comm] at rel
      exact eq_neg_of_add_eq_zero_left rel
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [g]
      field_simp

/-- A single factorial drop in the cost bound at L. -/
theorem dropCost (L M s b : ℤ) (hb : 0 ≤ b) (hs : 0 ≤ s) (hm : 0 ≤ M)
    (floor : b*L ≤ s+M) : b*(L-M) ≤ s := by
  by_cases he : b = 0
  · simpa [he]
  have h := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) hm
  linarith

/-- The whole run in (222), after summing the individual drop bounds. -/
theorem runCost (L M u v b x y : ℤ) (hl : 0 < L) (hm : 0 ≤ M)
    (big : 2*M ≤ L) (ends : v ≤ u)
    (lo : y*L ≤ v) (hi : u < (x+1)*L)
    (cost : b*(L-M) ≤ u-v) :
    (y-x+b-1)*L^2 ≤ 2*M*(u-v) := by
  have f := mul_le_mul_of_nonneg_left cost hl.le
  have h : (y-x+b-1)*L*(L-M) ≤ M*(u-v) := by
    have e := mul_le_mul_of_nonneg_right
      (show (y-x-1)*L ≤ v-u by linarith) (show 0 ≤ L-M by omega)
    linarith
  by_cases pos : 0 ≤ y-x+b-1
  · have e := mul_le_mul_of_nonneg_left big (mul_nonneg pos hl.le)
    linarith
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg L))
      (mul_nonneg (by omega) (by omega))

theorem divisionStep (L M n b : ℤ) (big : 4*M < L)
    (live : L-M ≤ n) (half : 2*b ≤ n+M) : 3*b ≤ 2*n := by omega

theorem firstPole (n m L b : ℤ) (before : n < b*L)
    (after : b*L ≤ m) (M : ℤ) (window : m < n+M) :
    1 ≤ b*L-n ∧ b*L-n < M ∧ n = b*L-(b*L-n) := by omega

theorem movingWindow (a M h : ℤ) (far : 2*M+h ≤ a)
    (b : ℤ) (half : 2*b ≤ a+h) : b ≤ a-M := by omega

theorem clearWeight (u v y z : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (y * (v/u) - z)/v = y/u - z/v := by field_simp

theorem lens (x y : ℝ) (left : x^2+y^2 ≤ 1)
    (right : (1-x)^2+y^2 ≤ 1) : (x-1/2)^2+y^2 ≤ 3/4 := by linarith

#print axioms divisorRule
#print axioms dropCost
#print axioms runCost
#print axioms divisionStep
#print axioms firstPole
#print axioms movingWindow
#print axioms clearWeight
#print axioms lens

end FermatBinomialRank
