import frey_mazur.formal.Reading
import frey_mazur.formal.Zariski

set_option autoImplicit false
noncomputable section
namespace Coleman.Special
open AlgebraicGeometry CategoryTheory AV AV.Change AV.ExtensionPoints Set Reading
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B)
    {R : CommRingCat.{0}}
local notation "Ω" => AlgebraicClosure K

def rawPoint (y : B.Points) : Spec (.of Ω) ⟶ B.geometric.G.X.left := (up Ω y).left

omit [CharZero K] [Algebra (AlgebraicClosure K) ℂ] in
theorem ground (y : B.Points) : rawPoint y ≫ B.geometric.G.X.hom = 𝟙 _ :=
  (Over.w (up Ω y)).trans (src_id K)

def location (y : Subgraph.subgroup Q) := loc (rawPoint y.val)

theorem closure_eq : (Zariski.hull Q : Set B.geometric.G.X.left) =
    closure (range (location Q)) := by
  let f := (GroundHull.rational B.geometric).comp (Zariski.family Q)
  have eq : Orbit.place f = location Q := by
    funext y
    let t : Spec (.of Ω) ⟶ Spec (.of Ω) :=
      (GroundHull.unit Ω).inv.left ≫ (GeoFactor.link K).hom.left
    change rawPoint y.val (t (IsLocalRing.closedPoint Ω)) =
      rawPoint y.val (IsLocalRing.closedPoint Ω)
    rw [Subsingleton.elim (t (IsLocalRing.closedPoint Ω)) (IsLocalRing.closedPoint Ω)]
  change closure (range (Orbit.place f)) = _
  rw [eq]

theorem parametrized (y : Subgraph.subgroup Q) :
    ∃ z, Points.forget B ℂ (Q.parametrization z) = j Ω ℂ ≫ rawPoint y.val := by
  have e : ∃ z, includePt ℂ B y.val = Q.parametrization z := by
    obtain ⟨n,hn,x,k⟩ := y.property
    rw [← k]
    exact ⟨_,Q.torsion hn x⟩
  obtain ⟨z,hz⟩ := e
  exact ⟨z,by rw [← hz];rfl⟩

def scalars {F : Type} [Field F] (f : Spec R ⟶ Spec (.of F)) : F →+* R :=
  (Spec.preimage f).hom

variable (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v]

theorem evaluate (y : Subgraph.subgroup Q) (t : Spec (.of Ω) ⟶ Spec R)
    (ht : t ≫ v = rawPoint y.val) :
    (Spec.preimage t).hom.comp (scalars (v ≫ B.geometric.G.X.hom)) = RingHom.id Ω ∧
    ∃ z, Reading.image Q z ∈ range v ∧ ∀ r : R,
      coord Q v r z = algebraMap Ω ℂ ((Spec.preimage t).hom r) := by
  constructor
  · have eq : t ≫ (v ≫ B.geometric.G.X.hom) = 𝟙 _ := by
      rw [← Category.assoc,ht,ground]
    generalize (v ≫ B.geometric.G.X.hom) = u at *
    obtain ⟨φ,rfl⟩ := Spec.map_surjective u
    obtain ⟨ψ,rfl⟩ := Spec.map_surjective t
    rw [← Spec.map_comp,← Spec.map_id] at eq
    rw [scalars,Spec.preimage_map,Spec.preimage_map,← CommRingCat.hom_comp,Spec.map_injective eq]
    rfl
  obtain ⟨z,hz⟩ := parametrized Q y
  rw [← ht,← Category.assoc] at hz
  refine ⟨z,(enter v _).mpr ⟨_,hz.symm⟩,?_⟩
  intro r
  rw [coord,hz,get]
  obtain ⟨ψ,rfl⟩ := Spec.map_surjective t
  rw [Strong.value,j,← Spec.map_comp,Spec.preimage_map,Spec.preimage_map]
  rfl

#print axioms closure_eq
#print axioms parametrized
#print axioms evaluate
end Coleman.Special
end
