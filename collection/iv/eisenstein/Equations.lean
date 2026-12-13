import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Linear algebra of Lemma 15. R is the dual of the space of minimal equations,
V the space of vertical tangents, and U the two pure invariant obstruction
summands together. M records the within-row mixed summands. The other two
mixed positions in their exchange orbit start at zero.
-/
namespace MovingWeil

variable {k V R U M : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup R] [Module k R]
  [AddCommGroup U] [Module k U] [AddCommGroup M] [Module k M]

/-- Mixed vanishing, the pure edge bound and the relative lifting test
together force both the number of equations and the rank of their derivative.
The geometric origin of the inputs is explained in the paper. -/
theorem fourEquations
    (purePart : R →ₗ[k] U) (mixed : R →ₗ[k] M)
    (spanTest : ∀ r, purePart r = 0 → mixed r = 0 → r = 0)
    (exchange : M →ₗ[k] M)
    (fixed : ∀ r, (mixed r, (0 : M)) = (exchange 0, exchange (mixed r)))
    (allowed : U → Prop) (traceTest : ∀ r, allowed (purePart r))
    (edge : U →ₗ[k] (Fin 4 → k))
    (detect : ∀ u, allowed u → edge u = 0 → u = 0)
    (deriv : V →ₗ[k] R) (symbol : V →ₗ[k] (Fin 4 → k))
    (sectionMap : (Fin 4 → k) →ₗ[k] V)
    (regular : ∀ x, symbol (sectionMap x) = x)
    (necessary : ∀ v, deriv v = 0 → symbol v = 0) :
    Module.finrank k R = 4 ∧ Function.Surjective deriv := by
  let P := edge.comp purePart
  have hz (r : R) (h : P r = 0) : r = 0 := by
    apply spanTest
    · exact detect _ (traceTest r) h
    · simpa using congrArg Prod.fst (fixed r)
  have pinj : Function.Injective P := by
    intro a b h
    apply sub_eq_zero.mp
    exact hz _ (by rw [map_sub, h, sub_self])
  let f := P.comp (deriv.comp sectionMap)
  have inj : Function.Injective f := by
    intro a b h
    have hh : deriv (sectionMap (a - b)) = 0 := by
      rw [map_sub, map_sub]
      exact sub_eq_zero.mpr (pinj h)
    have eq := necessary _ hh
    rw [regular] at eq
    exact sub_eq_zero.mp eq
  have surj : Function.Surjective f := LinearMap.surjective_of_injective inj
  have psurj : Function.Surjective P := by
    intro y
    obtain ⟨x, hx⟩ := surj y
    exact ⟨deriv (sectionMap x), hx⟩
  constructor
  · simpa using (LinearEquiv.ofBijective P ⟨pinj, psurj⟩).finrank_eq
  · intro r
    obtain ⟨x, hx⟩ := surj (P r)
    exact ⟨sectionMap x, pinj hx⟩

end MovingWeil

#print axioms MovingWeil.fourEquations
