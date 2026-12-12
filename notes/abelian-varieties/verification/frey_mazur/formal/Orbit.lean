import frey_mazur.formal.Rational
import frey_mazur.formal.Components

set_option autoImplicit false
noncomputable section
namespace Coleman.Orbit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj AV Rational
variable {K : Type} [Field K] {A : AV K} {H : Type} [AddCommGroup H]
    (f : H →+ Additive (Pt A.G.X))

def place (x : H) := loc (Additive.toMul (f x))

def closed : Closeds A.G.X.left := ⟨closure (Set.range (place f)),isClosed_closure⟩

theorem mem (x) : place f x ∈ closed f := subset_closure ⟨x,rfl⟩

theorem translate (a b : Pt A.G.X) :
    (GrpObj.mulRight b).hom.left (loc a) = loc (a*b) := by
  rw [← Rational.comp]
  have e : a ≫ (GrpObj.mulRight b).hom = a*b := by
    change a ≫ lift (𝟙 _) (toUnit _ ≫ b) ≫ μ = a*b
    rw [comp_lift_assoc,Category.comp_id,comp_toUnit_assoc,toUnit_unit,Category.id_comp]
    rfl
  rw [e]

theorem irreducible (div : ∀ n : ℕ, 0 < n → ∀ y : H, ∃ x, n • x = y) :
    IsIrreducible (closed f : Set A.G.X.left) := by
  have := noeth A.G.X
  apply Components.image (place f) _ div
  intro z
  refine ⟨_,(GrpObj.mulRight (Additive.toMul (f z))).hom.left.continuous,?_⟩
  intro x
  rw [place,place,translate,map_add]
  rfl

theorem inverse {a : Pt A.G.X} (ha : loc a ∈ closed f) : loc (a ≫ ι) ∈ closed f := by
  have sub : Set.range (place f) ⊆ ι[A.G.X].left ⁻¹' (closed f : Set A.G.X.left) := by
    apply Set.range_subset_iff.mpr
    intro x
    have e := mem f (-x)
    rw [place,map_neg] at e
    exact e
  exact closure_minimal sub ((closed f).isClosed.preimage ι[A.G.X].left.continuous) ha

theorem stable {b : Pt A.G.X} (e : ∀ x : H, loc (Additive.toMul (f x) * b) ∈ closed f)
    {a : Pt A.G.X} (ha : loc a ∈ closed f) : loc (a*b) ∈ closed f := by
  let g := (GrpObj.mulRight b).hom.left
  have sub : Set.range (place f) ⊆ g ⁻¹' (closed f : Set A.G.X.left) :=
    Set.range_subset_iff.mpr fun x => by
      change g (loc (Additive.toMul (f x))) ∈ closed f
      unfold g
      rw [translate]
      exact e x
  rw [← translate]
  exact closure_minimal sub ((closed f).isClosed.preimage g.continuous) ha

theorem product {a b : Pt A.G.X} (ha : loc a ∈ closed f) (hb : loc b ∈ closed f) :
    loc (a*b) ∈ closed f := by
  apply stable f _ ha
  intro x
  rw [mul_comm]
  apply stable f _ hb
  intro y
  have h := mem f (y+x)
  rw [place,map_add] at h
  exact h

#print axioms irreducible
#print axioms inverse
#print axioms product

end Coleman.Orbit
end
