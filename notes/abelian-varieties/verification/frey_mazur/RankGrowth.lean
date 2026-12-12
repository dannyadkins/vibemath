import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-! Iterating short-span enlargement. The elements below need only be in a
finite-dimensional vector space. A lattice and its Rosati norm can be
specified through any increasing sequence of sets of short elements. -/
namespace Coleman

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem grow_span (ball : ℕ → Set V) (mono : Monotone ball)
    (step : ℕ → ℕ) (inc : ∀ b, b ≤ step b)
    (growth : ∀ b, Submodule.span ℚ (ball b) ≠ ⊤ →
      ∃ x ∈ ball (step b), x ∉ Submodule.span ℚ (ball b))
    (start R : ℕ) (dimension : Module.finrank ℚ V ≤ R) :
    Submodule.span ℚ (ball (step^[R] start)) = ⊤ := by
  let S := fun n => Submodule.span ℚ (ball (step^[n] start))
  have hstep (n : ℕ) : S n ≤ S (n + 1) := by
    dsimp only [S]
    rw [Function.iterate_succ_apply']
    exact Submodule.span_mono (mono (inc _))
  have hrank (n : ℕ) : S n = ⊤ ∨ n ≤ Module.finrank ℚ (S n) := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases h : S n = ⊤
      · exact Or.inl (top_unique (h ▸ hstep n : ⊤ ≤ S (n+1)))
      obtain ⟨x, hx, hn⟩ := growth _ h
      have hlt : S n < S (n + 1) := by
        refine lt_of_le_of_ne (hstep n) ?_
        intro he
        apply hn
        change x ∈ S n
        rw [he]
        dsimp only [S]
        rw [Function.iterate_succ_apply']
        exact Submodule.subset_span hx
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left h)
        (Submodule.finrank_lt_finrank_of_lt hlt)))
  rcases hrank R with h | h
  · exact h
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (le_trans dimension h))

#print axioms grow_span
end Coleman
