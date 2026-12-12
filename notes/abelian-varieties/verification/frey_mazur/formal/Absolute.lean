import frey_mazur.formal.Independent

set_option autoImplicit false
noncomputable section
namespace Coleman.Absolute
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] {X Y : Scheme.{0}}

theorem affine {R : CommRingCat} [IsIntegral (Spec R)] (f : Spec R ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (j : Spec (.of L) ⟶ Spec (.of K)) :
    IsIntegral (pullback f j : Scheme) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ,rfl⟩ := Spec.map_surjective j
  have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  let _ := ψ.hom.toAlgebra
  have := (affine_isIntegral_iff R).mp ‹_›
  have := Independent.domain (K := K) (R := R) (L := L)
  exact IsIntegral.of_isIso (pullbackSpecIso K R L).inv

omit [IsAlgClosed K] in
theorem patches (p : Y ⟶ X) [Surjective p] [IrreducibleSpace X] (𝒰 : X.OpenCover)
    (h : ∀ i, Nonempty (𝒰.X i) → IsIntegral (pullback (𝒰.f i) p : Scheme)) :
    IsIntegral Y := by
  have red : IsReduced Y := by
    rw [IsReduced.iff_of_openCover _ (𝒰.pullback₂ p)]
    intro i
    change 𝒰.I₀ at i
    by_cases n : Nonempty (𝒰.X i)
    · have := h i n
      exact inferInstanceAs (IsReduced (pullback (𝒰.f i) p : Scheme))
    refine @isReduced_of_isReduced_stalk _ ?_
    intro y
    exact (n ⟨pullback.fst (𝒰.f i) p y⟩).elim
  have ne : Nonempty Y := p.surjective.nonempty
  have irr (i : 𝒰.I₀) (hn : Nonempty (𝒰.X i)) :
      IsIrreducible (p ⁻¹' Set.range (𝒰.f i)) := by
    have := h i hn
    have r := (IrreducibleSpace.isIrreducible_univ _).image
      (pullback.snd (𝒰.f i) p) (pullback.snd (𝒰.f i) p).continuous.continuousOn
    rw [Set.image_univ,IsOpenImmersion.range_pullbackSnd] at r
    exact r
  have : PreirreducibleSpace Y := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    rintro U V u v ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨i,s,hs⟩ := 𝒰.exists_eq (p x)
    obtain ⟨j,t,ht⟩ := 𝒰.exists_eq (p y)
    have oi := (𝒰.f i).isOpenEmbedding.isOpen_range
    have oj := (𝒰.f j).isOpenEmbedding.isOpen_range
    obtain ⟨z,zi,zj⟩ := nonempty_preirreducible_inter oi oj ⟨p x,s,hs⟩ ⟨p y,t,ht⟩
    obtain ⟨w,rfl⟩ := p.surjective z
    obtain ⟨a,_,au,aj⟩ := (irr i ⟨s⟩).2 _ _ u (oj.preimage p.continuous)
      ⟨x,⟨s,hs⟩,hx⟩ ⟨w,zi,zj⟩
    obtain ⟨b,_,hb⟩ := (irr j ⟨t⟩).2 _ _ u v ⟨a,aj,au⟩ ⟨y,⟨t,ht⟩,hy⟩
    exact ⟨b,hb⟩
  have : IrreducibleSpace Y := ⟨ne⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

#print axioms affine
#print axioms patches
theorem geometric [IsIntegral X] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    GeometricallyIntegral f := by
  constructor
  intro L _ j Y u v hp
  have s : Surjective j := by
    constructor
    exact fun z => ⟨IsLocalRing.closedPoint L,Subsingleton.elim _ _⟩
  have g : IsIntegral (pullback f j : Scheme) := by
    apply patches (pullback.fst f j) X.affineCover
    intro i n
    have := isIntegral_of_isOpenImmersion (X.affineCover.f i)
    have ft : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
    have : IsIntegral (pullback (X.affineCover.f i ≫ f) j : Scheme) :=
      @affine K L _ _ _ _ this (X.affineCover.f i ≫ f) ft j
    exact IsIntegral.of_isIso (pullbackRightPullbackFstIso f j (X.affineCover.f i)).inv
  exact IsIntegral.of_isIso hp.isoPullback.inv

#print axioms geometric

end Coleman.Absolute
end
