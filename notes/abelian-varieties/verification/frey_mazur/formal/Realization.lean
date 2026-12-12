import frey_mazur.formal.Detection
import frey_mazur.formal.Radicial
import frey_mazur.formal.Subgraph
import frey_mazur.formal.Birational

set_option autoImplicit false
noncomputable section
namespace Coleman.Realization
open CategoryTheory AlgebraicGeometry AV AV.Change AV.Power Model Period GraphMap
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K}
local notation "Ω" => AlgebraicClosure K

theorem projection [IsAlgClosed K] (q : A.Hom B) (le : A.dim ≤ B.dim)
    (h : Detection.TorsionSurj q) : IsIso (raw q).hom.hom.left := by
  obtain ⟨eq,inj⟩ := Detection.detects q le h
  obtain ⟨fin,sur,fl,un⟩ := Radicial.scheme q eq inj
  have := integral_source A
  have := integral_source B
  exact Birational.iso B.G.X.hom (raw q).hom.hom.left

theorem factor {Z : AV Ω} (p : Z.Hom A.geometric) (r : Z.Hom B.geometric)
    (le : Z.dim ≤ A.dim) (sur : Detection.TorsionSurj p) :
    ∃ g : A.geometric.Hom B.geometric, comp g p = r := by
  let j := RingEquiv.ofBijective (algebraMap Ω (AlgebraicClosure Ω))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let _ : Algebra (AlgebraicClosure Ω) ℂ :=
    ((algebraMap Ω ℂ).comp j.symm.toRingHom).toAlgebra
  have b : Z.dim ≤ A.geometric.dim := by rw [Structure.dimension];exact le
  have iso := projection p b sur
  have c : Cover p := ⟨⟨inferInstance,inferInstance⟩,inferInstance,geom_reduced_unram _⟩
  exact c.factor r fun x hx => by
    rw [(Detection.detects p b sur).2 (hx.trans (map_zero _).symm),map_zero]

#print axioms projection
#print axioms factor

theorem algebraic (Q : Map A B) (env : Subgraph.Envelope Q.graph) :
    ∃ f : A.geometric.Hom B.geometric, Cross.action f = Q.F := by
  obtain ⟨Z,i,le,inj,inc⟩ := env
  let p := comp (geometric_map (π₁ A B)) i
  let r := comp (geometric_map (π₂ A B)) i
  have sur : Detection.TorsionSurj p := by
    intro n hn x hx
    obtain ⟨x,rfl⟩ := (GeoFactor.bij A).2 x
    rw [← map_nsmul,map_eq_zero_iff _ (GeoFactor.bij A).1] at hx
    obtain ⟨z,rfl⟩ := Cross.onto hn.pos hx
    obtain ⟨y,hy,e,_⟩ := Subgraph.lifts Q Z i inj inc hn.pos z
    exact ⟨y,hy,e⟩
  obtain ⟨f,hf⟩ := factor p r le sur
  have eq (z : Λ (d A)) (n : ℕ) (hn : 0 < n) :
      Cross.point B n (Cross.act f z) = Cross.point B n (Q.lattice z) := by
    obtain ⟨y,_,hy,ey⟩ := Subgraph.lifts Q Z i inj inc hn z
    apply (GeoFactor.bij B).1
    rw [← Cross.eval _ hn,← GeoFactor.eval,← hy,← pts_comp,hf]
    exact ey
  refine ⟨f,Hermitian.ext ?_⟩
  intro z
  rw [← Cross.act_eq,← Q.integral]
  apply congrArg vec
  funext j
  apply IntegralForm.sep 0
  intro p hp _
  have e : (Cross.act f z j : ZMod p) = (Q.lattice z j : ZMod p) :=
    congrFun ((Cross.eq_iff hp.pos _ _).mp (eq z p hp.pos)) j
  rw [IntegralForm.frac_eq hp.pos,IntegralForm.frac_eq hp.pos,e]

#print axioms algebraic

end Coleman.Realization
end
