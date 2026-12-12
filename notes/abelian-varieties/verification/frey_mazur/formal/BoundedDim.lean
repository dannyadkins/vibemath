import frey_mazur.formal.Coefficients
import frey_mazur.formal.Special

set_option autoImplicit false
noncomputable section
namespace Coleman.BoundedDim
open AlgebraicGeometry CategoryTheory Set Coefficients Special TopologicalSpace MvPolynomial
variable {F : Type} [Field F] {R S : CommRingCat.{0}} {g : ℕ}

theorem along (π : R ⟶ S) (f : Spec R ⟶ Spec (.of F)) :
    scalars (Spec.map π ≫ f) = π.hom.comp (scalars f) := by
  obtain ⟨k,rfl⟩ := Spec.map_surjective f
  rw [scalars,scalars,← Spec.map_comp,Spec.preimage_map,Spec.preimage_map]
  rfl

theorem test (π : R ⟶ S) (sur : Function.Surjective π.hom) (f : Spec R ⟶ Spec (.of F))
    [LocallyOfFiniteType (Spec.map π ≫ f)]
    (law : ∀ w : Fin (g+1) → R, ∃ d, ∃ a : Coefficients.Array F g d, a ≠ 0 ∧
        ∀ y : Spec S, Spec.map π y ∉ PrimeSpectrum.basicOpen (expr (scalars f) a w)) :
    topologicalKrullDim (Spec S) ≤ (g : WithBot ℕ∞) := by
  by_cases ne : Nonempty (PrimeSpectrum S)
  case neg =>
    rw [dim_coheight]
    exact iSup_le fun x => (ne ⟨x⟩).elim
  have := PrimeSpectrum.nonempty_iff_nontrivial.mp ne
  obtain ⟨n,p,_,sp,eq,dim⟩ := normalize (Spec.map π ≫ f)
  rw [dim]
  apply Nat.cast_le.mpr
  by_contra! gt
  obtain ⟨φ,rfl⟩ := Spec.map_surjective p
  have k : π.hom.comp (scalars f) = φ.hom.comp (C : F →+* MvPolynomial (Fin n) F) := by
    rw [← along,← eq,along]
    congr 1
    rw [scalars,space,Spec.preimage_map]
    rfl
  let vars : Fin (g+1) → MvPolynomial (Fin n) F := fun i => X (Fin.castLE gt i)
  choose w hw using fun i => sur (φ.hom (vars i))
  obtain ⟨d,a,ha,h⟩ := law w
  have e : π.hom (expr (scalars f) a w) = φ.hom (expr C a vars) := by
    rw [Coefficients.apply,Coefficients.apply,k,show π.hom ∘ w = φ.hom ∘ vars from funext hw]
  let o : PrimeSpectrum (MvPolynomial (Fin n) F) := ⟨⊥,inferInstance⟩
  obtain ⟨y,hy⟩ := (Spec.map φ).surjective o
  apply h y
  change π.hom (expr (scalars f) a w) ∉ (show PrimeSpectrum S from y).asIdeal
  rw [e]
  change expr C a vars ∉ (show PrimeSpectrum (MvPolynomial (Fin n) F) from Spec.map φ y).asIdeal
  rw [hy]
  exact more a ha gt

#print axioms along
#print axioms test

open Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency false in
theorem closed {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f]
    (Z : Closeds X)
    (law : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ X) [IsOpenImmersion v]
      (w : Fin (g+1) → R), ∃ d, ∃ a : Coefficients.Array F g d, a ≠ 0 ∧
      ∀ x : Spec R, v x ∈ Z → x ∉ PrimeSpectrum.basicOpen (expr (scalars (v ≫ f)) a w)) :
    topologicalKrullDim (ClosedSet.locus Z) ≤ (g : WithBot ℕ∞) := by
  let I := vanishingIdeal Z
  apply dim_cover I.subschemeCover.openCover
  intro U
  change X.affineOpens at U
  let v : Spec (Γ(X,U.1)) ⟶ X := U.2.isoSpec.inv ≫ U.1.ι
  let π := CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))
  have eq : Spec.map π ≫ v = I.subschemeCover.f U ≫ I.subschemeι := by
    rw [subschemeCover_map_subschemeι,glueDataObjι,Category.assoc]
  have hv : IsOpenImmersion v := by unfold v;infer_instance
  have hft : LocallyOfFiniteType (Spec.map π ≫ v ≫ f) := by
    rw [← Category.assoc,eq,Category.assoc]
    infer_instance
  apply test π (Ideal.Quotient.mk_surjective) (v ≫ f)
  intro w
  obtain ⟨d,a,ha,h⟩ := law v w
  refine ⟨d,a,ha,fun y => h _ ?_⟩
  change (Spec.map π ≫ v) y ∈ (Z : Set X)
  rw [eq,← ClosedSet.image]
  exact ⟨I.subschemeCover.f U y,rfl⟩

#print axioms closed
end Coleman.BoundedDim
end
