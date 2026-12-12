/-
The affine gluing construction and several proofs are adapted from
Mathlib/AlgebraicGeometry/Normalization.lean, Copyright (c) 2025 Andrew Yang.
Distributed under Apache 2.0 license as described in the mathlib LICENSE.
-/
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Coleman.Rel
open AlgebraicGeometry.Scheme AffineZariskiSite

variable {X Y : Scheme} {Ω : Type} [Field Ω]

def value (x : Spec (.of Ω) ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) :
    Γ(X, U) →+* Ω :=
  (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of Ω)).hom).hom

theorem restrict_value (x : Spec (.of Ω) ⟶ X) {U V : X.Opens} (i : V ≤ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(X, U)) :
    value x V h (X.presheaf.map (homOfLE i).op s) =
      value x U (h.trans (x.preimage_mono i)) s := by
  exact congr($(x.map_appLE_assoc h (homOfLE i).op (Scheme.ΓSpecIso (.of Ω)).hom) s)

theorem comp_value (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (U : Y.Opens)
    (h : ⊤ ≤ x ⁻¹ᵁ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    value x (f ⁻¹ᵁ U) h (f.app U s) = value (x ≫ f) U h s := by
  exact congr($((Scheme.Hom.comp_appLE_assoc x f U ⊤ h (Scheme.ΓSpecIso (.of Ω)).hom).symm) s)

theorem basic_of_ne (x : Spec (.of Ω) ⟶ X) {U : X.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (s : Γ(X, U)) (hne : value x U h s ≠ 0) :
    ⊤ ≤ x ⁻¹ᵁ X.basicOpen s := by
  have hu : IsUnit (x.appLE U ⊤ h s) := by
    have hu := (isUnit_iff_ne_zero.mpr hne).map (Scheme.ΓSpecIso (.of Ω)).inv.hom
    change IsUnit ((Scheme.ΓSpecIso (.of Ω)).inv ((Scheme.ΓSpecIso (.of Ω)).hom
      (x.appLE U ⊤ h s))) at hu
    simpa using hu
  have eq := Scheme.basicOpen_appLE x ⊤ U h s
  rw [Scheme.basicOpen_of_isUnit _ hu,top_inf_eq] at eq
  exact le_of_eq eq

/-- Identifications of Ω-valued points inside fibres. -/
structure Pairs (f : X ⟶ Y) (Ω : Type) [Field Ω] where
  rel : (Spec (.of Ω) ⟶ X) → (Spec (.of Ω) ⟶ X) → Prop
  eq : ∀ x y, rel x y → x ≫ f = y ≫ f

variable {f : X ⟶ Y} (D : Pairs f Ω)
namespace Pairs

def ring (U : Y.Opens) : Subring Γ(X, f ⁻¹ᵁ U) where
  carrier := {s | ∀ x y, D.rel x y → ∀ hx hy, value x _ hx s = value y _ hy s}
  zero_mem' := fun _ _ _ _ _ => by rw [map_zero,map_zero]
  one_mem' := fun _ _ _ _ _ => by rw [map_one,map_one]
  neg_mem' {a} ha := fun x y e hx hy => by rw [map_neg,map_neg,ha x y e hx hy]
  add_mem' {a b} ha hb := fun x y e hx hy => by
    rw [map_add,map_add,ha x y e hx hy,hb x y e hx hy]
  mul_mem' {a b} ha hb := fun x y e hx hy => by
    rw [map_mul,map_mul,ha x y e hx hy,hb x y e hx hy]

theorem over (U : Y.Opens) (s : Γ(Y, U)) : f.app U s ∈ D.ring U := by
  intro x y e hx hy
  rw [comp_value,comp_value]
  have aux : ∀ z w : Spec (.of Ω) ⟶ Y, z = w → ∀ h₁ h₂,
      value z U h₁ s = value w U h₂ s := by rintro z _ rfl _ _; rfl
  exact aux _ _ (D.eq _ _ e) _ _

theorem res_mem {U V : Y.Opens} (i : V ≤ U) (s : Γ(X, f ⁻¹ᵁ U)) (h : s ∈ D.ring U) :
    X.presheaf.map (homOfLE (f.preimage_mono i)).op s ∈ D.ring V := by
  intro x y e hx hy
  rw [restrict_value,restrict_value]
  exact h x y e _ _

def diagram : Y.Opensᵒᵖ ⥤ CommRingCat where
  obj U := .of (D.ring U.unop)
  map {V U} i :=
    CommRingCat.ofHom ((X.presheaf.map (homOfLE (f.preimage_mono i.unop.le)).op).hom.restrict
      _ _ (D.res_mem i.unop.le))
  map_id U := by simp; rfl
  map_comp i j := by
    simp only [← CommRingCat.ofHom_comp]
    rw [← homOfLE_comp (f.preimage_mono j.unop.le) (f.preimage_mono i.unop.le), op_comp]
    simp_rw [X.presheaf.map_comp]
    rfl

def baseMap : Y.presheaf ⟶ D.diagram where
  app U := CommRingCat.ofHom ((f.app U.unop).hom.codRestrict _ (D.over U.unop))
  naturality {U V} i := by ext x; exact Subtype.ext congr($(f.naturality i) x)

/-- Invariance on a principal open implies global invariance after
one multiplication by the defining equation. -/
theorem clear {U : Y.Opens} (r : Γ(Y, U)) (s : Γ(X, f ⁻¹ᵁ U))
    (h : X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op s ∈
      D.ring (Y.basicOpen r)) :
    s * f.app U r ∈ D.ring U := by
  intro x y e hx hy
  have a := D.over U r x y e hx hy
  rw [map_mul,map_mul]
  by_cases hn : value x _ hx (f.app U r) = 0
  · rw [← a,hn,mul_zero,mul_zero]
  have xh := basic_of_ne x hx _ hn
  have yh := basic_of_ne y hy _ (a ▸ hn : value y _ hy (f.app U r) ≠ 0)
  rw [← f.preimage_basicOpen] at xh yh
  have hs := h x y e xh yh
  rw [restrict_value,restrict_value] at hs
  rw [hs,a]

theorem sub_local {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
    (A : Subring S) (B : Subring T) [Algebra A B] (r : A) [IsLocalization.Away r.val T]
    (res : ∀ a : A, (algebraMap A B a).val = algebraMap S T a.val)
    (unit : IsUnit (algebraMap A B r))
    (mul : ∀ s, algebraMap S T s ∈ B → s * r.val ∈ A) : IsLocalization.Away r B := by
  apply IsLocalization.Away.mk r unit
  · intro b
    obtain ⟨n,s,h⟩ := IsLocalization.Away.surj r.val b.val
    have hs : algebraMap S T s ∈ B := by
      rw [← h,← res]
      exact B.mul_mem b.property (B.pow_mem (algebraMap A B r).property n)
    refine ⟨n+1,⟨_,mul s hs⟩,Subtype.ext ?_⟩
    simp only [Subring.coe_mul,Subring.coe_pow,res,map_mul,pow_succ,← mul_assoc,h]
  · intro a b e
    have eq := congrArg Subtype.val e
    rw [res,res] at eq
    obtain ⟨n,h⟩ := IsLocalization.Away.exists_of_eq r.val eq
    exact ⟨n,Subtype.ext (by simpa only [Subring.coe_mul,Subring.coe_pow] using h)⟩

variable [IsFinite f]

set_option backward.isDefEq.respectTransparency false in
theorem coherent : ((toOpensFunctor Y).op.whiskerLeft D.baseMap).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  let : Algebra Γ(Y, U.1) Γ(Y, Y.basicOpen r) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
  let : Algebra (D.ring U.1) (D.ring (Y.basicOpen r)) :=
    (D.diagram.map (homOfLE (Y.basicOpen_le r)).op).hom.toAlgebra
  let inst : Algebra Γ(X, f ⁻¹ᵁ U.1) Γ(X, f ⁻¹ᵁ Y.basicOpen r) :=
    (X.presheaf.map (homOfLE (f.preimage_mono (Y.basicOpen_le r))).op).hom.toAlgebra
  have : IsLocalization.Away r Γ(Y, Y.basicOpen r) := U.2.isLocalization_basicOpen _
  have : IsLocalization.Away (f.app _ r) Γ(X, f ⁻¹ᵁ Y.basicOpen r) := by
    let : Algebra Γ(X, f ⁻¹ᵁ U.1) Γ(X, X.basicOpen (f.app _ r)) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le _)).op).hom.toAlgebra
    dsimp +instances [inst]
    rw! (castMode := .all) [f.preimage_basicOpen r]
    exact isLocalization_basicOpen_of_qcqs (f.isCompact_preimage U.2.isCompact)
        (f.isQuasiSeparated_preimage U.2.isQuasiSeparated) (f.app _ r)
  change IsLocalization.Away (⟨_,D.over U.1 r⟩ : D.ring U.1) (D.ring (Y.basicOpen r))
  refine sub_local _ _ _ (fun _ => rfl) ?_ (D.clear r)
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Y.basicOpen r)) r).map
    (D.baseMap.app (.op (Y.basicOpen r))).hom
  change IsUnit ((Y.presheaf.map _ ≫ D.baseMap.app _) r) at hu
  rw [D.baseMap.naturality] at hu
  exact hu

#print axioms coherent

def data := relativeGluingData D.coherent

instance : (D.data.functor ⋙ Scheme.forget).IsLocallyDirected :=
  Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def scheme : Scheme := D.data.glued

def cover : D.scheme.OpenCover :=
  D.data.cover

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def q : X ⟶ D.scheme :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover Y).pullback₁ f)
    (fun U ↦
      (pullbackRestrictIsoRestrict f _).hom ≫
      (f ⁻¹ᵁ U.1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom <| (D.ring U.1).subtype) ≫ D.cover.f U) fun {U V : Y.AffineZariskiSite} i ↦ by
  have : (pullbackRestrictIsoRestrict f U.1).inv ≫
      Cover.trans ((directedCover Y).pullback₁ f) i ≫
      (pullbackRestrictIsoRestrict f V.1).hom = X.homOfLE
        (f.preimage_mono (toOpens_mono i.1.1)) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp +instances [Cover.trans, Cover.locallyDirectedPullbackCover]
  rw [← Iso.inv_comp_eq, reassoc_of% this, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc]
  dsimp [cover]
  rw [← colimit.w D.data.functor i]
  dsimp [data, relativeGluingData]
  rw [← Spec.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma ι_q (U : Y.affineOpens) :
    (f ⁻¹ᵁ U.1).ι ≫ D.q = (f ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom <| (D.ring U.1).subtype) ≫
        D.cover.f U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict f U.1).hom, ← Category.assoc]
  trans ((directedCover Y).pullback₁ f).f U ≫ D.q
  · congr 1; simp
  delta q
  generalize_proofs _ _ _ _ H
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ H _

def r : D.scheme ⟶ Y :=
  D.data.toBase

@[reassoc]
lemma ι_r (U : Y.affineOpens) :
    D.cover.f U ≫ D.r =
      Spec.map (D.baseMap.app (.op U.1)) ≫ U.2.fromSpec :=
  colimit.ι_desc _ _

set_option backward.isDefEq.respectTransparency.types false in
lemma r_preimage (U : Y.affineOpens) :
    D.r ⁻¹ᵁ U = (D.cover.f U).opensRange := by
  simpa using! D.data.toBase_preimage_eq_opensRange_ι U

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma q_r :
    D.q ≫ D.r = f := by
  refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top Y) f.base.1)) _ _ fun U ↦ ?_
  refine (D.ι_q_assoc _ _).trans ?_
  rw [D.ι_r, ← Spec.map_comp_assoc]
  change (f ⁻¹ᵁ U.1).toSpecΓ ≫ Spec.map (f.app _) ≫ U.2.fromSpec = (f ⁻¹ᵁ U.1).ι ≫ _
  simp

#print axioms q_r

set_option backward.isDefEq.respectTransparency false in
theorem local_q (P : MorphismProperty Scheme) [IsZariskiLocalAtTarget P]
    (h : ∀ U : Y.affineOpens, P (Spec.map (CommRingCat.ofHom (D.ring U.1).subtype))) :
    P D.q := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) (fun U : Y.affineOpens => D.r ⁻¹ᵁ U)
    (by rw [← Scheme.Hom.preimage_iSup,iSup_affineOpens_eq_top]; simp)]
  intro U
  let e := IsOpenImmersion.isoOfRangeEq (D.r ⁻¹ᵁ U).ι (D.cover.f U)
    (by simpa using congr($(D.r_preimage U).1))
  have he : D.q ⁻¹ᵁ D.r ⁻¹ᵁ U = f ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage,D.q_r]
  let j := IsOpenImmersion.isoOfRangeEq (D.q ⁻¹ᵁ D.r ⁻¹ᵁ U).ι (f ⁻¹ᵁ U).ι
    (by simp [he])
  rw [← MorphismProperty.cancel_left_of_respectsIso P j.inv,
    ← MorphismProperty.cancel_left_of_respectsIso P (U.2.preimage f).isoSpec.inv,
    ← MorphismProperty.cancel_right_of_respectsIso P _ e.hom]
  convert! h U
  rw [← cancel_mono (D.cover.f U)]
  simp [e,j,D.ι_q]

theorem subtype_finite (U : Y.affineOpens) : (D.ring U.1).subtype.Finite :=
  RingHom.Finite.of_comp_finite (f := (D.baseMap.app (.op U.1)).hom) (f.finite_app _ U.2)

set_option backward.isDefEq.respectTransparency.types false in
instance : IsFinite D.q :=
  D.local_q @IsFinite fun U => (IsFinite.SpecMap_iff _).mpr (D.subtype_finite U)

instance : Surjective D.q :=
  D.local_q _ fun U => ⟨(D.subtype_finite U).to_isIntegral.comap_surjective Subtype.val_injective⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem flat (h : ∀ U : Y.affineOpens, (D.ring U.1).subtype.Flat) : Flat D.q :=
  D.local_q @Flat fun U => Flat.SpecMap_iff.mpr (h U)

theorem finite_sub {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (A : Subring S) (u : R →+* A) (hu : (A.subtype.comp u).Finite) : u.Finite := by
  let _ := u.toAlgebra
  let _ := (A.subtype.comp u).toAlgebra
  have : Module.Finite R S := hu
  let j : A →ₗ[R] S :=
    { toFun := A.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective j Subtype.val_injective

set_option backward.isDefEq.respectTransparency false in
theorem finite_r (noeth : ∀ U : Y.affineOpens, IsNoetherianRing Γ(Y, U.1)) : IsFinite D.r := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) _
    (iSup_affineOpens_eq_top _)]
  intro U
  let e := IsOpenImmersion.isoOfRangeEq (D.r ⁻¹ᵁ U).ι (D.cover.f U)
      (by simpa using congr($(D.r_preimage U).1))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.inv,
    ← MorphismProperty.cancel_right_of_respectsIso @IsFinite _ U.2.isoSpec.hom]
  have := noeth U
  have h : (D.baseMap.app (.op U)).hom.Finite :=
    finite_sub (D.ring U.1) _ (f.finite_app _ U.2)
  convert! (IsFinite.SpecMap_iff _).mpr h
  rw [← cancel_mono U.2.fromSpec]
  simp [IsAffineOpen.isoSpec_hom, e, ι_r]

#print axioms finite_r
#print axioms flat

set_option backward.isDefEq.respectTransparency false in
theorem point_eq (U : Y.affineOpens) (x y : Spec (.of Ω) ⟶ X)
    (hx : ⊤ ≤ x ⁻¹ᵁ f ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ f ⁻¹ᵁ U) :
    x ≫ D.q = y ≫ D.q ↔ ∀ a : D.ring U.1, value x _ hx a = value y _ hy a := by
  have formula (z : Spec (.of Ω) ⟶ X) (h : ⊤ ≤ z ⁻¹ᵁ f ⁻¹ᵁ U) :
      z ≫ D.q = Spec.map (CommRingCat.ofHom ((value z _ h).comp (D.ring U.1).subtype)) ≫
        D.cover.f U := by
    change _ = Spec.map (CommRingCat.ofHom (D.ring U.1).subtype ≫ z.appLE _ ⊤ h ≫
      (Scheme.ΓSpecIso (.of Ω)).hom) ≫ _
    rw [Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc,
      ← Scheme.isoSpec_Spec_hom]
    have hz := IsAffineOpen.SpecMap_appLE_fromSpec z (U.2.preimage f)
      (isAffineOpen_top _) h
    rw [IsAffineOpen.fromSpec_top] at hz
    have hs := D.ι_q U
    rw [← (U.2.preimage f).toSpecΓ_fromSpec,← Category.assoc] at hs
    have hq : (U.2.preimage f).fromSpec ≫ D.q =
        Spec.map (CommRingCat.ofHom (D.ring U.1).subtype) ≫ D.cover.f U := by
      rw [← cancel_epi (U.2.preimage f).isoSpec.hom,← Category.assoc]
      exact hs
    rw [← hq,← Category.assoc (Spec.map _),hz,Category.assoc _ z,Iso.hom_inv_id_assoc]
  rw [formula x hx,formula y hy,cancel_mono,Spec.map_injective.eq_iff]
  constructor
  · intro h t
    exact congr($h t)
  · intro h
    ext t
    exact h t

#print axioms point_eq
#print axioms subtype_finite

end Pairs

section
variable {R T : CommRingCat} {U : X.Opens}

def read (x : Spec R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) ⟶ R :=
  x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso R).hom

@[reassoc]
theorem read_spec (x : Spec R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) (hU : IsAffineOpen U) :
    Spec.map (read x h) ≫ hU.fromSpec = x := by
  unfold read
  rw [Spec.map_comp,Category.assoc,IsAffineOpen.SpecMap_appLE_fromSpec x hU
    (isAffineOpen_top _) h,IsAffineOpen.fromSpec_top,← Scheme.isoSpec_Spec_hom,
    Iso.hom_inv_id_assoc]

theorem read_eq (x : Spec R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) (hU : IsAffineOpen U)
    (u : Γ(X, U) ⟶ R) (hu : Spec.map u ≫ hU.fromSpec = x) : read x h = u := by
  apply Spec.map_injective
  rw [← cancel_mono hU.fromSpec,read_spec,hu]

theorem read_comp (x : Spec R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) (hU : IsAffineOpen U)
    (u : R ⟶ T) (ht : ⊤ ≤ (Spec.map u ≫ x) ⁻¹ᵁ U) :
    read (Spec.map u ≫ x) ht = read x h ≫ u := by
  apply read_eq _ _ hU
  rw [Spec.map_comp,Category.assoc,read_spec]

theorem land (hU : IsAffineOpen U) (u : Γ(X, U) ⟶ R) :
    ⊤ ≤ (Spec.map u ≫ hU.fromSpec) ⁻¹ᵁ U := by
  simp [hU.fromSpec_preimage_self]

theorem lands_pre (x : Spec R ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U) (u : R ⟶ T) :
    ⊤ ≤ (Spec.map u ≫ x) ⁻¹ᵁ U := by
  rw [Scheme.Hom.comp_preimage,top_unique h,Scheme.Hom.preimage_top]

#print axioms read_comp
end
end Coleman.Rel
end
