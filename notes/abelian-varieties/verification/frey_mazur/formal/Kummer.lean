import frey_mazur.formal.Ground
import frey_mazur.formal.EvenSections

set_option autoImplicit false
noncomputable section
namespace Coleman.Kummer
open AV AV.ExtensionPoints Ground EvenSections Filter Topology
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Points.top
variable {K : Type} [Field K] [Algebra (AlgebraicClosure K) ℂ] {A : AV K}
local notation "Ω" => AlgebraicClosure K

structure Coordinates (A : AV K) where
  I : Type
  J : Type
  X : Values A ℂ → I → ℂ
  W : Values A ℂ → J → ℂ
  ν : Values A ℂ → I
  D : I → Set A.G.X.left
  opened : ∀ i, IsOpen (D i)
  support : ∀ y i, X y i ≠ 0 ↔ pos y ∈ D i
  even : ∀ y, X (-y) = X y
  choice : ∀ y z, (∀ i, X y i ≠ 0 ↔ X z i ≠ 0) → ν y = ν z
  unit : ∀ y, X y (ν y) = 1
  first : ∀ y, X y (ν 0) ≠ 0 → ν y = ν 0
  separates : ∀ y, y ≠ 0 → ∃ i, X y i ≠ X 0 i * X y (ν 0)
  ratios : ∀ i j, Regular (D i) (fun y => X y j / X y i)
  squares : ∀ i j, Regular (D i) (fun y => W y j / X y i ^ 2)

namespace Coordinates
variable (C : Coordinates A)

theorem inside (y : Values A ℂ) : pos y ∈ C.D (C.ν y) :=
  (C.support _ _).mp (by rw [C.unit]; exact one_ne_zero)

theorem invariant (x : A.Points) (σ : Gal K) :
    C.ν (includePt ℂ A (action A σ x)) = C.ν (includePt ℂ A x) :=
  C.choice _ _ fun i => by rw [C.support,C.support,Ground.fixed]

theorem field (x : A.Points) (j : C.J) :
    ∃ t : Ω, C.W (includePt ℂ A x) j = algebraMap Ω ℂ t ∧ ∀ σ : Gal K,
      C.W (includePt ℂ A (action A σ x)) j = algebraMap Ω ℂ (σ t) := by
  obtain ⟨t,f,g⟩ := Ground.equiv (C.squares _ j) x (C.inside _)
  refine ⟨t,by simpa only [C.unit,one_pow,div_one] using f,fun σ => ?_⟩
  have h := g σ
  rw [← C.invariant x σ] at h
  simpa only [C.unit,one_pow,div_one] using h

variable [CharZero K]

def series : Series (Universal.cover A) where
  I := C.I
  J := C.J
  X := C.X
  W := C.W
  ν := C.ν
  even := C.even
  index y := C.choice _ _ fun i => by rw [C.even]
  unit := C.unit
  first := C.first
  separates := C.separates
  domain x := by
    have h : Continuous (pos ∘ Universal.cover A) :=
      Ground.continuous.comp (Universal.covering A).continuous
    filter_upwards [h.continuousAt.eventually ((C.opened _).mem_nhds (C.inside (Universal.cover A x)))] with z hz
    exact (C.support _ _).mpr hz
  one x i := Ground.differentiable (C.ratios _ i) x (C.inside _)
  two x j := Ground.differentiable (C.squares _ j) x (C.inside _)

#print axioms invariant
#print axioms field
#print axioms series
end Coordinates
end Coleman.Kummer
end
