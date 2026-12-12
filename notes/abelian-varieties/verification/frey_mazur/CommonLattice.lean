import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.Module.Torsion.Free
/-! The commutant test in the Coleman argument. -/
namespace Coleman
open Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Pointwise commutation on a cyclic corner would imply global commutation.
The image of the source idempotent is a simple module for the commutant C. -/
theorem corner_zero (C : Subalgebra k (Module.End k V)) (f e : Module.End k V)
    (source : ∀ x, f (e x) = f x)
    (comm : ∀ c ∈ C, ∀ x, e (c x) = c (e x))
    (cyclic : ∀ x, e x ≠ 0 → ∀ y, ∃ c ∈ C, c (e x) = e y)
    (outside : ¬ ∀ c ∈ C, ∀ y, f (c y) = c (f y))
    (x : V) (hx : ∀ c ∈ C, f (c x) = c (f x)) : e x = 0 := by
  by_contra h
  apply outside
  intro c hc y
  obtain ⟨d, hd, hdy⟩ := cyclic x h y
  have step : ∀ b ∈ C, f (b (e x)) = b (f x) := by
    intro b hb
    rw [← comm b hb, source, hx b hb]
  have hcd : f (c (d (e x))) = c (d (f x)) := step (c * d) (C.mul_mem hc hd)
  rw [← source (c y), comm c hc, ← source y, ← hdy, hcd, step d hd]

/-- The largest C-stable part of each graph is the same horizontal subspace.
The parameter can be any nonzero scalar. -/
theorem graph_core (C : Subalgebra k (Module.End k V)) (f e : Module.End k V)
    (source : ∀ x, f (e x) = f x)
    (comm : ∀ c ∈ C, ∀ x, e (c x) = c (e x))
    (cyclic : ∀ x, e x ≠ 0 → ∀ y, ∃ c ∈ C, c (e x) = e y)
    (outside : ¬ ∀ c ∈ C, ∀ y, f (c y) = c (f y))
    (t : k) (ht : t ≠ 0) (x y : V) :
    (∀ c ∈ C, c y = t • f (c x)) ↔ e x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = t • f x := h 1 C.one_mem
    have hx : ∀ c ∈ C, f (c x) = c (f x) := by
      intro c hc
      apply smul_right_injective V ht
      change t • f (c x) = t • c (f x)
      rw [← h c hc, hy, map_smul]
    have he := corner_zero C f e source comm cyclic outside x hx
    exact ⟨he, by rw [hy, ← source x, he, map_zero, smul_zero]⟩
  · rintro ⟨he, rfl⟩ c hc
    rw [map_zero, ← source (c x), comm c hc, he, map_zero, map_zero, smul_zero]

section Common
variable {X I S : Type*}

/-- A bijection between two lattices commuting with the test operators maps
their common stable part onto itself. -/
theorem preserves_common (C : I → X → X) (L : S → Set X) (D : Set X)
    (common : ∀ t x, (∀ c, C c x ∈ L t) ↔ x ∈ D)
    (a : X ≃ X) (s t : S) (ha : ∀ x, a x ∈ L t ↔ x ∈ L s)
    (hcomm : ∀ c x, C c (a x) = a (C c x)) :
    ∀ x, a x ∈ D ↔ x ∈ D := by
  intro x
  rw [← common t, ← common s x]
  simp only [hcomm, ha]

/-- A common-lattice rigidity criterion forces the marked quotients apart. -/
theorem separated {P : Type*} (C : I → X → X) (L : S → Set X) (D : Set X)
    (common : ∀ t x, (∀ c, C c x ∈ L t) ↔ x ∈ D)
    (distinct : Function.Injective L)
    (point : S → P)
    (transport : ∀ s t, point s = point t → ∃ a : X ≃ X,
      (∀ x, a x ∈ L t ↔ x ∈ L s) ∧ (∀ c x, C c (a x) = a (C c x)) ∧
      ((∀ x, a x ∈ D ↔ x ∈ D) → ∀ x, a x = x)) :
    Function.Injective point := by
  intro s t h
  obtain ⟨a, ha, hc, rigid⟩ := transport s t h
  have idA := rigid (preserves_common C L D common a s t ha hc)
  apply distinct
  ext x
  simpa only [idA] using (ha x).symm

end Common
#print axioms graph_core
#print axioms separated
end Coleman
