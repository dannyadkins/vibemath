import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Choose

namespace FreyMazur

/-- Galois descent of a marked isomorphism. The restriction of a conjugate
to the marked torsion is the conjugate restriction. If the restriction is
Galois invariant and distinguishes the allowed isomorphisms, so is the map. -/
theorem marked_map_descent {G I R : Type*} [Group G] [MulAction G I] [MulAction G R]
    (res : I → R) (faithful : Function.Injective res)
    (natural : ∀ (s : G) (i : I), res (s • i) = s • res i) (i : I)
    (fixed : ∀ s : G, s • res i = res i) : ∀ s : G, s • i = i := by
  intro s
  exact faithful ((natural s i).trans (fixed s))

section Axes
variable {A B Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]

/-- A map into a quotient factors through its first embedded axis when its
composite to the complementary quotient vanishes. Applied on algebraic
points, the factor comes from the inverse of the closed axis embedding. -/
theorem lift_axis (i : A →+ Y) (hi : Function.Injective i) (pi : Y →+ B)
    (hex : ∀ y, pi y = 0 → ∃ a, i a = y) (k : A →+ Y) (hz : ∀ a, pi (k a) = 0) :
    ∃ u : A →+ A, i.comp u = k := by
  choose u hu using fun a => hex (k a) (hz a)
  let U : A →+ A :=
    { toFun := u
      map_zero' := hi (by rw [hu, map_zero, map_zero])
      map_add' := fun a b => hi (by rw [hu, map_add, map_add, hu, hu]) }
  exact ⟨U, AddMonoidHom.ext hu⟩

/-- A homomorphism from a product is fixed by both of its restrictions. -/
theorem axes_determine (f g : (A × B) →+ Y)
    (ha : ∀ a, f (a,0) = g (a,0)) (hb : ∀ b, f (0,b) = g (0,b)) : f = g := by
  ext ⟨a,b⟩
  calc f (a,b) = f ((a,0) + (0,b)) := by simp
       _ = g (a,0) + g (0,b) := by rw [map_add, ha, hb]
       _ = g (a,b) := by rw [← map_add]; simp

end Axes

/-- An isomorphism identifying both axes identifies both kernels. -/
theorem marked_kernels_eq {A B X Y : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
    (q : (A × B) →+ X) (q' : (A × B) →+ Y) (h : X ≃+ Y)
    (ha : ∀ a, h (q (a,0)) = q' (a,0)) (hb : ∀ b, h (q (0,b)) = q' (0,b)) :
    q.ker = q'.ker := by
  have he := axes_determine (h.toAddMonoidHom.comp q) q' ha hb
  ext x
  change q x = 0 ↔ q' x = 0
  have hx : h (q x) = q' x := DFunLike.congr_fun he x
  rw [← hx, map_eq_zero_iff _ h.injective]

#print axioms marked_map_descent
#print axioms lift_axis
#print axioms marked_kernels_eq
end FreyMazur
