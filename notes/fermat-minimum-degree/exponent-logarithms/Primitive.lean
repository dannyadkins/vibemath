import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace FermatPrimitive
open Polynomial

variable {K : Type*} [Field K]

/-- After the diagonal computation each adjusted numerator is divisible
by the apparent pole factor, with the predicted degree saving. -/
theorem remove_pole {a d b : K} {n : ℕ} (hn : 2 ≤ n)
    {F G c : K[X]} (hd : F.natDegree ≤ n-1)
    (hg : G.natDegree ≤ 2) (hc : c.natDegree+2 ≤ n-1)
    (hf : F.eval a = -d) (hG : G.eval a = -b)
    (h : c.eval a * b = d) :
    ∃ R : K[X], F - c*G = (X-C a)*R ∧ R.natDegree ≤ n-2 := by
  have hz : X-C a ∣ F-c*G := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, hf, hG, h]
  obtain ⟨R, eq⟩ := hz
  refine ⟨R, eq, ?_⟩
  by_cases hr : R = 0
  · simp [hr]
  have deg : (F-c*G).natDegree ≤ n-1 :=
    (natDegree_sub_le _ _).trans
      (max_le hd (natDegree_mul_le.trans (by omega)))
  rw [eq, natDegree_mul (X_sub_C_ne_zero a) hr, natDegree_X_sub_C] at deg
  omega

/-- Two primitives of degree at most 2p differing by a polynomial
in X^p agree when the latter has three distinct roots. -/
theorem three_values (a b c : K) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : K[X]) (deg : f.natDegree ≤ 2)
    (ha : f.eval a = 0) (hb : f.eval b = 0) (hc : f.eval c = 0) :
    f = 0 := by
  classical
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' f {a,b,c}
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp [hab,hac,hbc]
    omega

theorem only_one (n a b c d : ℕ) (h : n ≤ 10)
    (eq : 2*a+3*b+5=n) (eq' : 2*c+3*d+5=n) :
    a=c ∧ b=d := by omega

theorem only_one_even (n a b c d : ℕ) (h : n ≤ 13) (he : n%2=0)
    (eq : 2*a+3*b+5=n) (eq' : 2*c+3*d+5=n) :
    a=c ∧ b=d := by omega

theorem first_two_even (a b : ℕ) :
    2*a+3*b+5=14 ↔ (a=3 ∧ b=1) ∨ (a=0 ∧ b=3) := by omega

/-- Evaluation at zero of the adjusted fifth primitive. -/
theorem pair (B₃ B₅ T₃ T₅ c : K)
    (h₃ : 9*T₃ = B₃) (h₅ : 54*T₅ = 5*B₅) (hc : 5*B₃*c = 3*B₅) :
    135*(-2*T₅+2*c*T₃) = -7*B₅ := by
  linear_combination -5*h₅ + 30*c*h₃ + 6*hc

/-- Vanishing of the rank-one residual in index eight is
independent of the parameter off the exceptional divisors. -/
theorem rank_one (Δ J a b a₀ b₀ : K) (hΔ : Δ ≠ 0)
    (hJ : J ≠ 0) (h₀ : a₀ ≠ 0) :
    (b*Δ*J-(a*Δ)/(a₀*Δ)*(b₀*Δ*J)=0) ↔ b*a₀-a*b₀=0 := by
  have eq : b*Δ*J-(a*Δ)/(a₀*Δ)*(b₀*Δ*J) =
      (Δ*J/a₀)*(b*a₀-a*b₀) := by field_simp
  rw [eq, mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero hΔ hJ) h₀)]

#print axioms remove_pole
#print axioms three_values
#print axioms only_one_even
#print axioms first_two_even
#print axioms pair
#print axioms rank_one

end FermatPrimitive
