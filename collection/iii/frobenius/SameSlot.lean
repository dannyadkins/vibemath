import Sieve

namespace Uniformity.Sieve
open Finset

/-- A weighted distribution on points with a *chosen slot*. Each test must
refer to that same slot. No normalization of the weights is required.
A is a diagonal second-moment bound and B controls each off-diagonal pair. -/
theorem sameSlot {T I : Type*} [Fintype T] [Fintype I]
    (w : T → ℚ) (test : I → T → ℚ) (hw : ∀ t, 0 ≤ w t)
    (κ A B : ℚ) (hb : 0 ≤ B)
    (diag : ∀ i, (∑ t, w t * (test i t - κ) * (test i t - κ)) ≤ A)
    (cross : ∀ i j, i ≠ j →
      (∑ t, w t * (test i t - κ) * (test j t - κ)) ≤ B) :
    (∑ t, if (∑ i, test i t) = 0 then w t else 0) * (Fintype.card I * κ)^2 ≤
      Fintype.card I * A + (Fintype.card I : ℚ)^2 * B := by
  classical
  let v (i : I) (t : T) := test i t - κ
  have center (t : T) : (∑ i, test i t) - Fintype.card I * κ = ∑ i, v i t := by
    simp [v, sum_sub_distrib]
  have expand (t : T) : w t * ((∑ i, test i t) - Fintype.card I * κ)^2 =
      ∑ i, ∑ j, w t * v i t * v j t := by
    rw [center t, sq, ← mul_assoc, mul_sum]
    simp only [← sum_mul, ← mul_sum]
  apply missing_class w (fun t => ∑ i, test i t) hw
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ ≤ ∑ i : I, ∑ j : I, ((if j = i then A else 0) + B) := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        rw [ite_eq_left rfl]
        exact (diag i).trans (le_add_of_nonneg_right hb)
      · rw [ite_eq_right h, zero_add]
        exact cross i j (Ne.symm h)
    _ = _ := by
      simp [sum_add_distrib, sq, mul_add, mul_assoc]

end Uniformity.Sieve

#print axioms Uniformity.Sieve.sameSlot
