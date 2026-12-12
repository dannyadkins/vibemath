import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-!
A marked diagram is a point of a change-of-basis action. The homomorphism
π forgets all matrices except those acting on the input. This calculation
works both for the two Betti diagrams and for the comparison equations.
-/
namespace PeriodDecision.Diagrams
variable {G B X : Type*} [Group G] [Group B] [MulAction G X]
variable (π : G →* B)

/-- Marked restrictions of isomorphisms from x to y. -/
def solutions (x y : X) : Set B :=
  {b | ∃ g : G, g • x = y ∧ π g = b}

theorem compose {x y z : X} {u v : B}
    (hu : u ∈ solutions π y z) (hv : v ∈ solutions π x y) :
    u * v ∈ solutions π x z := by
  obtain ⟨g,hg,rfl⟩ := hu
  obtain ⟨h,hh,rfl⟩ := hv
  exact ⟨g*h,by rw [mul_smul,hh,hg],map_mul _ _ _⟩

theorem reverse {x y : X} {u : B} (hu : u ∈ solutions π x y) :
    u⁻¹ ∈ solutions π y x := by
  obtain ⟨g,rfl,rfl⟩ := hu
  exact ⟨g⁻¹, inv_smul_smul g x, map_inv _ _⟩

/-- A single étale transport identifies a twisted diagram with a coset. -/
theorem coset {x y : X} {c : B} (hc : c ∈ solutions π x y) (b : B) :
    b ∈ solutions π x y ↔ c⁻¹ * b ∈ solutions π x x := by
  refine ⟨compose π (reverse π hc),fun h => ?_⟩
  simpa using compose π hc h

/-- Conjugate the coefficients of the comparison first. Transport the
Betti diagram second. This yields the comparison for the new diagram. -/
theorem transport {x y : X} {c : B} (hc : c ∈ solutions π x y) (d : X) (b : B) :
    b ∈ solutions π d x ↔ c * b ∈ solutions π d y := by
  refine ⟨compose π hc,fun h => ?_⟩
  simpa using compose π (reverse π hc) h

theorem sameComponent {x y : X} {c : B} (hc : c ∈ solutions π x y) :
    solutions π x y = solutions π x x ↔ c ∈ solutions π x x := by
  refine ⟨fun h => h ▸ hc,fun h => ?_⟩
  exact Set.ext fun b => (coset π hc b).trans (coset π h b).symm

/-- The conjugate comparison locus equals the original one exactly on
the identity component. The last assumption identifies the comparison
locus after transporting both diagrams, in the fixed input bases. -/
theorem fieldCriterion {x y d d' : X} {c p : B} (hc : c ∈ solutions π x y)
    (hp : p ∈ solutions π d x) (same : solutions π d' y = solutions π d x) :
    solutions π d' x = solutions π d x ↔ solutions π x y = solutions π x x := by
  rw [sameComponent π hc]
  constructor
  · intro eq
    have t := (transport π hc d' p).mp (eq.symm ▸ hp)
    rw [same] at t
    simpa using compose π t (reverse π hp)
  · intro component
    ext b
    exact (transport π hc d' b).trans ((Set.ext_iff.mp same (c*b)).trans
      (transport π component d b).symm)

#print axioms compose
#print axioms reverse
#print axioms coset
#print axioms transport
#print axioms sameComponent
#print axioms fieldCriterion
end PeriodDecision.Diagrams
