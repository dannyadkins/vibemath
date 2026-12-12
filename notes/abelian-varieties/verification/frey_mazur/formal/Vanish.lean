import frey_mazur.formal.Coefficients
import frey_mazur.formal.Meromorphic
import frey_mazur.formal.Special

set_option autoImplicit false
noncomputable section
namespace Coleman.Vanish
open AlgebraicGeometry CategoryTheory AV AV.Change Set Reading Special Coefficients
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B) {R : CommRingCat.{0}}
    (v : Spec R ⟶ B.geometric.G.X.left) [IsOpenImmersion v] (w : Fin (A.dim+1) → R)
local notation "Ω" => AlgebraicClosure K

theorem on_points :
    ∃ d, ∃ a : Coefficients.Array Ω A.dim d, a ≠ 0 ∧
      ∀ y : Subgraph.subgroup Q, ∀ t : Spec (.of Ω) ⟶ Spec R,
        t ≫ v = rawPoint y.val →
        (Spec.preimage t).hom (expr (scalars (v ≫ B.geometric.G.X.hom)) a w) = 0 := by
  by_cases e : ∃ z, Reading.image Q z ∈ range v
  · obtain ⟨z,hz⟩ := e
    obtain ⟨d,_,c,hc,h⟩ := Meromorphic.relation Q v w hz
    obtain ⟨a,ha,s⟩ := descend Ω c hc
    refine ⟨d,a,ha,?_⟩
    intro y t ht
    obtain ⟨k,x,hx,ev⟩ := Special.evaluate Q v y t ht
    rw [Coefficients.apply,k]
    apply s
    specialize h x hx
    simpa only [Fractions.eval,ev,Function.comp_apply] using h
  · refine ⟨1,1,one_ne_zero,?_⟩
    intro y t ht
    obtain ⟨_,z,hz,_⟩ := Special.evaluate Q v y t ht
    exact (e ⟨z,hz⟩).elim

theorem on_hull :
    ∃ d, ∃ a : Coefficients.Array Ω A.dim d, a ≠ 0 ∧
      ∀ x : Spec R, v x ∈ Zariski.hull Q →
        x ∉ PrimeSpectrum.basicOpen (expr (scalars (v ≫ B.geometric.G.X.hom)) a w) := by
  obtain ⟨d,a,ha,h⟩ := on_points Q v w
  refine ⟨d,a,ha,?_⟩
  intro x hx hne
  let r := expr (scalars (v ≫ B.geometric.G.X.hom)) a w
  let O := v '' (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R))
  have ho : IsOpen O := v.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen r).isOpen
  change v x ∈ (Zariski.hull Q : Set B.geometric.G.X.left) at hx
  rw [closure_eq Q] at hx
  obtain ⟨_,⟨b,hb,hv⟩,y,rfl⟩ := mem_closure_iff.mp hx O ho ⟨x,hne,rfl⟩
  obtain ⟨t,ht⟩ := (enter v (rawPoint y.val)).mp ⟨b,hv⟩
  have eq : b = loc t := v.isOpenEmbedding.injective (hv.trans (congrArg loc ht.symm))
  rw [eq] at hb
  exact (basic t r).mp hb (h y t ht)

#print axioms on_points
#print axioms on_hull
end Coleman.Vanish
end
