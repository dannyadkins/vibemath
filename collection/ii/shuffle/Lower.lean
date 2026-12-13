import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace Lower
variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The ungraded nilpotent generation argument. C 0 is the whole
    space, C 1 is spanned by brackets and C d eventually vanishes.
    No choice of homogeneous splitting is used. -/
theorem lift_generators (br : L →ₗ[F] L →ₗ[F] L) (A : Submodule F L)
    (closed : ∀ a ∈ A, ∀ b ∈ A, br a b ∈ A)
    (C : ℕ → Submodule F L)
    (first : C 1 ≤ Submodule.span F {z | ∃ x y, br x y = z})
    (left : ∀ n x, x ∈ C n → ∀ y, br x y ∈ C (n+1))
    (right : ∀ n y, y ∈ C n → ∀ x, br x y ∈ C (n+1))
    (nil : ∃ d, C (d+1) = ⊥)
    (surj : ⊤ ≤ A ⊔ C 1) : A = ⊤ := by
  have all : ∀ n, ⊤ ≤ A ⊔ C (n+1) := by
    intro n
    induction n with
    | zero => exact surj
    | succ n ih =>
      refine surj.trans (sup_le le_sup_left (first.trans (Submodule.span_le.mpr ?_)))
      rintro z ⟨x,y,rfl⟩
      obtain ⟨a,ha,c,hc,hx⟩ := Submodule.mem_sup.mp (ih (show x ∈ (⊤ : Submodule F L) from trivial))
      obtain ⟨b,hb,d,hd,hy⟩ := Submodule.mem_sup.mp (ih (show y ∈ (⊤ : Submodule F L) from trivial))
      exact Submodule.mem_sup.mpr ⟨br a b, closed _ ha _ hb, br a d + br c y,
        (C _).add_mem (right _ _ hd _) (left _ _ hc _), by
          rw [← add_assoc,← map_add,hy,← LinearMap.add_apply,← map_add,hx]⟩
  obtain ⟨d,hd⟩ := nil
  have h := all d
  exact top_unique (by simpa [hd] using h)

#print axioms lift_generators
end Lower
