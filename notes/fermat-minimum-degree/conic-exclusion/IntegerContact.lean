import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic

namespace FermatIntegerContact

/-- A weighted coefficient bound tested once at H stays strict at every
larger p when no weighted degree exceeds the order of contact. -/
theorem budget_above_cutoff {ι : Type*} (I : Finset ι) (a k : ι → ℕ)
    (H p n : ℕ) (hH : 0 < H) (hp : H ≤ p) (hk : ∀ i ∈ I, k i ≤ n)
    (small : ∑ i ∈ I, a i * H^(k i) < H^n) :
    ∑ i ∈ I, a i * p^(k i) < p^n := by
  have term (i : ι) (hi : i ∈ I) :
      H^n * (a i * p^(k i)) ≤ p^n * (a i * H^(k i)) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hk i hi)
    have hpow : H^j ≤ p^j := Nat.pow_le_pow_left hp j
    rw [hj, pow_add, pow_add]
    nlinarith only [Nat.mul_le_mul_left (a i * H^(k i) * p^(k i)) hpow]
  have scaled : H^n * (∑ i ∈ I, a i * p^(k i)) ≤ p^n * (∑ i ∈ I, a i * H^(k i)) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum term
  have strict := Nat.mul_lt_mul_of_pos_left small (pow_pos (lt_of_lt_of_le hH hp) n)
  have final := lt_of_le_of_lt scaled strict
  rw [Nat.mul_comm (p^n) (H^n)] at final
  exact Nat.lt_of_mul_lt_mul_left final

/-- An integral polynomial relation with high p-adic contact becomes an
exact equality under the weighted size bound. -/
theorem integer_relation {ι : Type*} (I : Finset ι) (a : ι → ℤ) (i j : ι → ℕ)
    (p M A : ℤ) (w n : ℕ) (hp : 0 ≤ p) (height : |M| ≤ A*p^w)
    (small : ∑ k ∈ I, |a k| * A^(j k) * p^(i k+w*j k) < p^n)
    (cong : p^n ∣ ∑ k ∈ I, a k * p^(i k) * M^(j k)) :
    ∑ k ∈ I, a k * p^(i k) * M^(j k) = 0 := by
  apply Int.eq_zero_of_abs_lt_dvd cong
  refine lt_of_le_of_lt (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_) small
  apply Finset.sum_le_sum
  intro k hk
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hp, pow_add, pow_mul]
  have hpow := pow_le_pow_left₀ (abs_nonneg M) height (j k)
  rw [mul_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg (a k)) (pow_nonneg hp (i k)))
  nlinarith only [hmul]

#print axioms budget_above_cutoff
#print axioms integer_relation
end FermatIntegerContact
