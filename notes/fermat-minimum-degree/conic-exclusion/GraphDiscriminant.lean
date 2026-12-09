import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace FermatGraphDiscriminant

/-- The places of simple vanishing pay for twice the truncated count minus
the count with multiplicities. The finite sum may contain places of depth zero. -/
theorem simple_places {ι : Type*} (s : Finset ι) (depth : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    2 * (∑ i ∈ s, if 0 < depth i then w i else 0) -
      (∑ i ∈ s, (depth i : ℝ)*w i) ≤
      ∑ i ∈ s, if depth i = 1 then w i else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rcases Nat.lt_trichotomy (depth i) 1 with h | h | h
  · have hz : depth i=0 := by omega
    simp [hz]
  · simp [h, two_mul]
  · have h₂ : (2:ℝ) ≤ depth i := by exact_mod_cast (show 2 ≤ depth i by omega)
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    linarith only [mul_le_mul_of_nonneg_right h₂ (hw i hi)]

/-- In a two-block partition, nonnegativity of the first block's discriminant
controls the cost of replacing its degree by the larger degree. -/
theorem complementary_degree_bound (d l M W₁ W₂ A error lower : ℝ)
    (hd : d ≤ l) (hl : 0 ≤ l)
    (hneg : -M ≤ W₁) (htotal : W₁+W₂ ≤ A)
    (hdis : lower ≤ d*W₁+l*W₂+error) :
    lower ≤ l*A+(l-d)*M+error := by
  nlinarith only [hdis, mul_le_mul_of_nonneg_left htotal hl,
    mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hd)]

#print axioms simple_places
#print axioms complementary_degree_bound
end FermatGraphDiscriminant
