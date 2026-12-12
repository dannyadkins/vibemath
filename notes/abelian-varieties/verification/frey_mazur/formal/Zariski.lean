import frey_mazur.formal.GroundHull
import frey_mazur.formal.Realization

set_option autoImplicit false
noncomputable section
namespace Coleman.Zariski
open AlgebraicGeometry TopologicalSpace AV AV.Change
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B)

def family := (GeoFactor.send B).comp (Subgraph.subgroup Q).subtype

def hull := GroundHull.space (family Q)

theorem divisible : ∀ n : ℕ, 0 < n → ∀ y : Subgraph.subgroup Q, ∃ x, n • x = y := by
  intro n hn y
  obtain ⟨x,hx,e⟩ := Subgraph.divisible Q hn y.val y.property
  exact ⟨⟨x,hx⟩,Subtype.ext e⟩

theorem integral : IsIrreducible (hull Q : Set B.geometric.G.X.left) :=
  GroundHull.integral (family Q) (divisible Q)

def Small : Prop :=
  topologicalKrullDim (ClosedSet.locus (hull Q)) ≤ (A.dim : WithBot ℕ∞)

theorem envelope (h : Small Q) : Subgraph.Envelope Q := by
  obtain ⟨Y,i,le,inj,pt⟩ := GroundHull.result (family Q) (divisible Q) A.dim h
  exact ⟨Y,i,le,inj,fun x hx => pt ⟨x,hx⟩⟩

theorem algebraic (h : Small Q.graph) :
    ∃ f : A.geometric.Hom B.geometric, Cross.action f = Q.F :=
  Realization.algebraic Q (envelope _ h)

#print axioms integral
#print axioms envelope
#print axioms algebraic

end Coleman.Zariski
end
