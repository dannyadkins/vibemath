import frey_mazur.formal.Reading

set_option autoImplicit false
noncomputable section
namespace Coleman.Periodic
open AlgebraicGeometry CategoryTheory AV.ExtensionPoints Filter Topology Set Reading
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B)
    {R S : CommRingCat.{0}}

theorem factor : ∃ f : Values A ℂ → Values B ℂ, Continuous f ∧
    ∀ z, f (Universal.cover A z) = Q.parametrization z := by
  have h : Function.FactorsThrough (⇑Q.parametrization) (⇑(Universal.cover A)) := by
    intro x y e
    exact sub_eq_zero.mp ((map_sub Q.parametrization x y).symm.trans
      (Q.periodic _ (by rw [map_sub,e,sub_self])))
  obtain ⟨f,hf⟩ := (Function.factorsThrough_iff _).mp h
  have c : Continuous f := ((Universal.covering A).isOpenMap.isQuotientMap
    (Universal.covering A).continuous (Universal.onto A)).continuous_iff.mpr
      (by rw [← hf];exact Q.continuous)
  exact ⟨f,c,fun z => congrFun hf.symm z⟩

variable (f : Values A ℂ → Values B ℂ) (e : ∀ z, f (Universal.cover A z) = Q.parametrization z)

def retrieve (v : Spec R ⟶ B.geometric.G.X.left) (r : R) (y : Values A ℂ) :=
  Reading.read v r (Points.forget B ℂ (f y))

def domainOf (v : Spec R ⟶ B.geometric.G.X.left) :=
  (view B ∘ f) ⁻¹' range v

omit [CharZero K] in
theorem opened (cf : Continuous f) (v : Spec R ⟶ B.geometric.G.X.left)
    [IsOpenImmersion v] : IsOpen (domainOf f v) :=
  (IsOpenImmersion.isOpen_range v).preimage ((Reading.continuous B).comp cf)

include e

theorem translated (v : Spec R ⟶ B.geometric.G.X.left) (r : R) :
    retrieve f v r ∘ Universal.cover A = coord Q v r := by
  funext z
  rw [Function.comp_apply,retrieve,e,coord]

theorem smooth (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v]
    (r : R) (x : Holomorphic.V A) (hx : Universal.cover A x ∈ domainOf f v) :
    DifferentiableAt ℂ (retrieve f v r ∘ Universal.cover A) x := by
  rw [translated Q f e]
  apply dif
  change view B (f (Universal.cover A x)) ∈ range v at hx
  rw [e] at hx
  exact hx

theorem regular (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v]
    (r : R) (y : Values A ℂ) (hy : y ∈ domainOf f v) : ContinuousAt (retrieve f v r) y := by
  obtain ⟨x,rfl⟩ := Universal.onto A y
  rw [ContinuousAt,← (Universal.covering A).isOpenMap.map_nhds_eq
    ((Universal.covering A).continuous.continuousAt (x := x)), tendsto_map'_iff]
  exact (smooth Q f e v r x hy).continuousAt

#print axioms factor
#print axioms smooth
#print axioms regular
end Coleman.Periodic
end
