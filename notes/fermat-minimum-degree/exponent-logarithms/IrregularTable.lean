import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Action.End
import Mathlib.Tactic.Linarith

namespace FermatIrregularTable

/-- For two full charts it suffices that the third has a quotient-degree bound. -/
theorem clear (p c k L : ℤ) (hc : c ≤ p-2) (hk : 2*k+3 ≤ p)
    (hl : 0 ≤ L) (hb : L*(p-c) ≤ c) : L ≤ p-2-k := by nlinarith

variable {M : Type*} [AddCommGroup M]

theorem cyclic_sum (A R : M →+ M) (h1 : ∀ x, A (R x) = R (R (A x)))
    (h2 : ∀ x, A (R (R x)) = R (A x)) (m : M) :
    m - A m + (R m - A (R m)) + (R (R m) - A (R (R m))) =
        (m - A m) + R (m - A m) + R (R (m - A m)) := by
  simp only [map_sub, h2, h1]
  abel

variable {K I J T : Type*} [Field K] [Fintype I] [Fintype J]

/-- Remove the harmonic column by subtracting the row of index one.
The two blocks have independent coefficients. -/
theorem eliminate (a : I → K) (b : J → K) (H : T → K)
    (Q : T → I → K) (E : T → J → K) (u : I → K) (C : K)
    (one : ∑ i, a i * u i = C)
    (eq : ∀ k, (∑ i, a i * Q k i) = C*H k + ∑ j, b j * E k j)
    (indep : ∀ x : I → K, ∀ y : J → K,
      (∀ k, (∑ i, x i * (Q k i - u i * H k)) = ∑ j, y j * E k j) →
       ∀ i, x i = 0) : ∀ i, a i = 0 := by
  apply indep a b
  intro k
  simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, eq, one]
  exact add_sub_cancel_left _ _

#print axioms clear
#print axioms cyclic_sum
#print axioms eliminate
end FermatIrregularTable
