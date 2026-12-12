import frey_mazur.formal.Infinitesimal

set_option autoImplicit false
noncomputable section
namespace Coleman.Birational
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] [CharZero K]
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def Unique (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ (L : Type) [Field L], Function.Injective fun f : S →+* L => f.comp (algebraMap R S)

theorem field (L : Type) [Field L] [Algebra K L] (h : Unique K L) :
    Function.Surjective (algebraMap K L) := by
  have : IsPurelyInseparable K L := by
    rw [isPurelyInseparable_iff_subsingleton_emb,subsingleton_iff]
    intro f g
    apply AlgHom.toRingHom_injective
    exact h _ (f.comp_algebraMap.trans g.comp_algebraMap.symm)
  exact IsPurelyInseparable.surjective_algebraMap_of_isSeparable _ _

variable [IsDomain R] [IsDomain S] [Module.FaithfullyFlat R S]

theorem field_lift [CharZero R] (h : Unique R S) (s : S) :
    ∃ a b : R, b ≠ 0 ∧ algebraMap R S a = s * algebraMap R S b := by
  let j := algebraMap S (FractionRing S)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have inj' : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective _ _
  have mono : Function.Injective (j.comp (algebraMap R S)) := inj.comp inj'
  let i : FractionRing R →+* FractionRing S := IsFractionRing.lift mono
  have e (x : R) : i (algebraMap R _ x) = j (algebraMap R S x) :=
    IsFractionRing.lift_algebraMap mono _
  let := i.toAlgebra
  have hu : Unique (FractionRing R) (FractionRing S) := by
    intro L _ f g eq
    apply IsFractionRing.ringHom_ext (A := S)
    have he : f.comp j = g.comp j := by
      apply h
      ext x
      simpa only [RingHom.comp_apply,← e] using
        (show f (i (algebraMap R _ x)) = g (i (algebraMap R _ x)) from
          DFunLike.congr_fun eq (algebraMap R _ x))
    exact fun x => DFunLike.congr_fun he x
  obtain ⟨x,hx⟩ := field _ hu (j s)
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have nz := nonZeroDivisors.ne_zero hb
  have nz' := (map_ne_zero_iff _ inj).mpr ((map_ne_zero_iff _ inj').mpr nz)
  change i _ = _ at hx
  rw [map_div₀,e,e,div_eq_iff nz'] at hx
  exact ⟨a,b,nz,inj (by rw [map_mul,hx])⟩

theorem ring [CharZero R] (h : Unique R S) : Function.Bijective (algebraMap R S) := by
  have inj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective _ _
  refine ⟨inj,fun s => ?_⟩
  obtain ⟨a,b,nz,eq⟩ := field_lift h s
  have mem : a ∈ Ideal.span ({b} : Set R) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {b}),
      Ideal.mem_comap,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,eq]
    exact dvd_mul_left _ _
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp mem
  refine ⟨c,mul_left_cancel₀ ((map_ne_zero_iff _ inj).mpr nz) ?_⟩
  rw [← map_mul,eq,mul_comm]

omit [Module.FaithfullyFlat R S] [IsDomain R] [IsDomain S] in
theorem unique {U V : CommRingCat} (p : U ⟶ V)
    [u : UniversallyInjective (Spec.map p)] : let _ := p.hom.toAlgebra; Unique U V := by
  intro _ L _ f g eq
  have e : Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g) := by
    have test : ∀ (T : Type) [Field T], Function.Injective
        (fun x : Spec (.of T) ⟶ Spec V => x ≫ Spec.map p) :=
      ((tfae_universallyInjective (Spec.map p)).out 1 2).mp u
    apply test L
    change Spec.map _ ≫ Spec.map p = Spec.map _ ≫ Spec.map p
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext eq)
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

theorem affine {U V : CommRingCat} (j : Spec U ⟶ Spec (.of K))
    [IsIntegral (Spec U)] [IsIntegral (Spec V)] (p : U ⟶ V)
    [u : UniversallyInjective (Spec.map p)] [s : Surjective (Spec.map p)]
    [fl : Flat (Spec.map p)] : IsIso (Spec.map p) := by
  have := (affine_isIntegral_iff U).mp ‹_›
  have := (affine_isIntegral_iff V).mp ‹_›
  obtain ⟨i,_⟩ := Spec.map_surjective j
  have : CharZero U := ⟨fun a b eq => Nat.cast_injective (R := K)
    (i.hom.injective (by rw [map_natCast,map_natCast,eq]))⟩
  rw [Flat.SpecMap_iff] at fl
  algebraize [p.hom]
  have : Module.FaithfullyFlat U V :=
    Module.FaithfullyFlat.of_comap_surjective (Spec.map p).surjective
  have : IsIso p := (ConcreteCategory.isIso_iff_bijective p).mpr (ring (unique p))
  infer_instance

#print axioms field_lift
#print axioms ring
#print axioms affine

set_option maxHeartbeats 900000 in
theorem iso {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] (j : Y ⟶ Spec (.of K))
    (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f] [UniversallyInjective f] : IsIso f := by
  wlog hY : ∃ R, Y = Spec R with recIso
  · rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms Scheme) Y.affineCover]
    intro i
    dsimp [Scheme.Cover.pullbackHom]
    let t := Y.affineCover.f i
    by_cases h : Nonempty ↥(Y.affineCover.X i)
    · have := isIntegral_of_isOpenImmersion t
      have : Nonempty ↥(pullback f t : Scheme) :=
        (pullback.snd f t).surjective.nonempty
      have := isIntegral_of_isOpenImmersion (pullback.fst f t)
      have : UniversallyInjective (pullback.snd f t) :=
        MorphismProperty.of_isPullback (.of_hasPullback f t) (inferInstance : UniversallyInjective f)
      exact recIso (t ≫ j) (pullback.snd f t) ⟨_,rfl⟩
    have : IsEmpty ↥(Y.affineCover.X i) := not_nonempty_iff.mp h
    exact isIso_of_isEmpty _
  obtain ⟨U,rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S with recAffine
  · have isoX : IsAffine X := isAffine_of_isAffineHom f
    let e := X.isoSpec
    have : IsIso e.hom := Iso.isIso_hom e
    have : IsIntegral (Spec Γ(X, ⊤)) := IsIntegral.of_isIso e.hom
    have : UniversallyInjective (e.inv ≫ f) := MorphismProperty.comp_mem _ _ _ (inferInstance : UniversallyInjective e.inv) (inferInstance : UniversallyInjective f)
    rw [← isIso_comp_left_iff e.inv]
    exact recAffine (K := K) (X := Spec Γ(X, ⊤)) U j (e.inv ≫ f) ⟨_,rfl⟩
  obtain ⟨V,rfl⟩ := hX
  obtain ⟨p,rfl⟩ := Spec.map_surjective f
  exact affine j p

#print axioms iso

end Coleman.Birational
end
