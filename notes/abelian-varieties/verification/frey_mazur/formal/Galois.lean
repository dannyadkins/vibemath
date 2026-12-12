import frey_mazur.formal.Chart
import frey_mazur.formal.Change
import frey_mazur.formal.Baire

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonObj GrpObj
namespace Coleman.AV.Change
variable {K : Type} [Field K]

section
variable {G W P : Type} [Group G] [Ring W] [AddCommGroup P]

/-- A faithful representation stable under pointwise conjugation
defines an integral linear action. -/
theorem linear_action (ρ : W →+* AddMonoid.End P) (inj : Function.Injective ρ)
    (a : G → P →+ P) (one : ∀ x, a 1 x = x)
    (mul : ∀ g h x, a (g*h) x = a g (a h x))
    (stable : ∀ g w, ∃ z, ∀ x, ρ z (a g x) = a g (ρ w x)) :
    ∃ α : G →* (W ≃ₗ[ℤ] W), ∀ g w x, ρ (α g w) (a g x) = a g (ρ w x) := by
  choose F hF using stable
  have onto (g : G) : Function.Surjective (a g) := by
    intro x
    exact ⟨a g⁻¹ x,by rw [← mul,mul_inv_cancel,one]⟩
  have test (g : G) {v w : W} (h : ∀ x, ρ v (a g x) = ρ w (a g x)) : v = w := by
    apply inj
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := onto g x
    exact h x
  have add (g : G) (v w : W) : F g (v+w) = F g v + F g w := by
    apply test g
    intro x
    rw [hF,map_add ρ,map_add ρ]
    change a g (ρ v x + ρ w x) = ρ (F g v) (a g x) + ρ (F g w) (a g x)
    rw [map_add,hF,hF]
  have idF (w : W) : F 1 w = w := by
    apply test 1
    intro x
    rw [hF,one,one]
  have mulF (g h : G) (w : W) : F (g*h) w = F g (F h w) := by
    apply test (g*h)
    intro x
    rw [hF,mul,mul,hF,hF]
  let u (g : G) : W ≃+ W :=
    { toFun := F g
      invFun := F g⁻¹
      left_inv := fun w => by rw [← mulF, inv_mul_cancel,idF]
      right_inv := fun w => by rw [← mulF,mul_inv_cancel,idF]
      map_add' := add g }
  let α : G →* (W ≃ₗ[ℤ] W) :=
    { toFun := fun g => (u g).toIntLinearEquiv
      map_one' := LinearEquiv.ext idF
      map_mul' := fun g h => LinearEquiv.ext (mulF g h) }
  exact ⟨α,hF⟩

end

variable {A : AV K}

abbrev scalar (σ : Gal K) : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure K)) := (sourceMap σ).left

theorem scalar_mul (σ τ : Gal K) : scalar (σ * τ) = scalar σ ≫ scalar τ := by
  unfold scalar sourceMap
  simp only [Over.homMk_left,← Spec.map_comp]
  rfl

theorem scalar_one : scalar (1 : Gal K) = 𝟙 _ := by
  change Spec.map (𝟙 _) = 𝟙 _
  rw [Spec.map_id]

theorem act_one (x : A.Points) : action A 1 x = x := by
  apply Aff.pt_inj
  change scalar (1 : Gal K) ≫ Aff.pt x = _
  rw [scalar_one,Category.id_comp]

theorem act_mul (σ τ : Gal K) (x : A.Points) :
    action A (σ*τ) x = action A σ (action A τ x) := by
  apply Aff.pt_inj
  change scalar (σ*τ) ≫ Aff.pt x = scalar σ ≫ scalar τ ≫ Aff.pt x
  rw [scalar_mul,Category.assoc]

theorem act_onto (σ : Gal K) : Function.Surjective (action A σ) :=
  fun x => ⟨action A σ⁻¹ x,by rw [← act_mul,mul_inv_cancel,act_one]⟩

abbrev π (A : AV K) : A.geometric.G.X.left ⟶ A.G.X.left :=
  projection (AlgebraicClosure K) A

def tag (A : AV K) (σ : Gal K) : A.geometric.G.X.left ⟶ A.geometric.G.X.left :=
  pullback.lift (π A) (A.geometric.G.X.hom ≫ scalar σ) (by
    rw [Category.assoc,show scalar σ ≫ j K (AlgebraicClosure K) = j K (AlgebraicClosure K)
      from Over.w (sourceMap σ)]
    exact pullback.condition)

@[reassoc]
theorem tag_proj (σ : Gal K) : tag A σ ≫ π A = π A := pullback.lift_fst ..

@[reassoc]
theorem tag_hom (σ : Gal K) :
    tag A σ ≫ A.geometric.G.X.hom = A.geometric.G.X.hom ≫ scalar σ :=
  pullback.lift_snd ..

theorem tag_inv (σ : Gal K) : tag A σ⁻¹ ≫ tag A σ = 𝟙 _ := by
  apply pullback.hom_ext
  · change (tag A σ⁻¹ ≫ tag A σ) ≫ π A = 𝟙 _ ≫ π A
    rw [Category.assoc,tag_proj,tag_proj,Category.id_comp]
  · change (tag A σ⁻¹ ≫ tag A σ) ≫ A.geometric.G.X.hom = 𝟙 _ ≫ A.geometric.G.X.hom
    rw [Category.assoc,tag_hom,tag_hom_assoc,← scalar_mul,inv_mul_cancel,
      scalar_one,Category.comp_id,Category.id_comp]

local notation "Ω" => AlgebraicClosure K

theorem src_id (K : Type) [Field K] : (src K (AlgebraicClosure K)).hom = 𝟙 _ := by
  change Spec.map (𝟙 _) = 𝟙 _
  rw [Spec.map_id]

theorem up_hom (a : A.Points) : (up Ω a).left ≫ A.geometric.G.X.hom = 𝟙 (Spec (.of Ω)) :=
  (Over.w _).trans (src_id K)

theorem up_tag (σ : Gal K) (a : A.Points) :
    (up Ω (action A σ a)).left ≫ tag A σ = scalar σ ≫ (up Ω a).left := by
  apply pullback.hom_ext
  · change (_ ≫ tag A σ) ≫ π A = (scalar σ ≫ _) ≫ π A
    rw [Category.assoc,tag_proj,Category.assoc]
    exact (up_fst Ω (action A σ a)).trans
      (congrArg (fun z => scalar σ ≫ z) (up_fst Ω a).symm)
  · change (_ ≫ tag A σ) ≫ A.geometric.G.X.hom =
      (scalar σ ≫ _) ≫ A.geometric.G.X.hom
    rw [Category.assoc,tag_hom,← Category.assoc,up_hom,Category.id_comp,
      Category.assoc,up_hom,Category.comp_id]

def conjugate (σ : Gal K) (u : A.geometric.EndRing) :
    A.geometric.G.X ⟶ A.geometric.G.X :=
  Over.homMk (tag A σ ≫ (raw u).hom.hom.left ≫ tag A σ⁻¹) (by
    rw [Category.assoc,Category.assoc,tag_hom,← Category.assoc (raw u).hom.hom.left,
      Over.w,tag_hom_assoc,← scalar_mul,mul_inv_cancel,scalar_one,Category.comp_id])

def geoRep (A : AV K) : A.geometric.EndRing →+* AddMonoid.End A.Points := rep Ω A

theorem geo_inj (A : AV K) : Function.Injective (geoRep A) := rep_inj Ω A

theorem conjugate_eval (σ : Gal K) (u : A.geometric.EndRing) (a : A.Points) :
    evaluate Ω (conjugate σ u) (action A σ a) = action A σ (geoRep A u a) := by
  apply Aff.pt_inj
  change ((up Ω (action A σ a)).left ≫ tag A σ ≫ (raw u).hom.hom.left ≫ tag A σ⁻¹) ≫ π A =
    scalar σ ≫ ((up Ω a).left ≫ (raw u).hom.hom.left) ≫ π A
  rw [← Category.assoc,up_tag]
  simp only [Category.assoc,tag_proj]

theorem stable_action (σ : Gal K) (u : A.geometric.EndRing) :
    ∃ v : A.geometric.EndRing, ∀ x, geoRep A v (action A σ x) =
      action A σ (geoRep A u x) := by
  let m : AddMonoid.End A.Points := (action A σ).comp ((geoRep A u).comp (action A σ⁻¹))
  have e (x : A.Points) : m (action A σ x) = action A σ (geoRep A u x) := by
    change action A σ (geoRep A u (action A σ⁻¹ (action A σ x))) = _
    rw [← act_mul,inv_mul_cancel,act_one]
  have hm : m ∈ (geoRep A).range := by
    apply rep_im Ω (conjugate σ u)
    intro x
    obtain ⟨a,rfl⟩ := act_onto σ x
    exact (conjugate_eval σ u a).trans (e a).symm
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,fun x => by rw [hv,e]⟩

theorem commutes (σ : Gal K) (u : A.geometric.EndRing)
    (h : ∀ x, geoRep A u (action A σ x) = action A σ (geoRep A u x)) :
    tag A σ ≫ (raw u).hom.hom.left = (raw u).hom.hom.left ≫ tag A σ := by
  have eq : conjugate σ u = (raw u).hom.hom := by
    apply eval_inj Ω (A := A)
    funext x
    obtain ⟨a,rfl⟩ := act_onto σ x
    exact (conjugate_eval σ u a).trans (h a).symm
  have f := congrArg Over.Hom.left eq
  change tag A σ ≫ (raw u).hom.hom.left ≫ tag A σ⁻¹ = (raw u).hom.hom.left at f
  have e := congrArg (fun z => z ≫ tag A σ) f
  simpa only [Category.assoc,tag_inv,Category.comp_id] using e

#print axioms commutes
#print axioms stable_action

theorem point_lc (a : A.Points) : IsLocallyConstant (fun σ => action A σ a) := by
  let p : PrimeSpectrum (AlgebraicClosure K) := Classical.arbitrary _
  obtain ⟨U,hU,mem,_⟩ := exists_isAffineOpen_mem_and_subset
    (show Aff.pt a p ∈ (⊤ : A.G.X.left.Opens) from trivial)
  have ha : ⊤ ≤ Aff.pt a ⁻¹ᵁ U := by
    intro t _
    have et : t = p := Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) t p
    rw [et]
    exact mem
  let x : Aff.On A U := ⟨a,ha⟩
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ A.G.X.hom)
  have lf : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp lf
  algebraize [φ.hom]
  let u : Γ(A.G.X.left, U) →ₐ[K] Ω := ⟨Aff.ev x,Aff.scalars hU hφ x⟩
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType K Γ(A.G.X.left, U)).out
  have lc := Continuity.finite_list s hs u
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [lc.eventually_eq σ] with τ hτ
  refine congrArg (fun y : Aff.On A U => y.val)
    (show Aff.actOn τ x = Aff.actOn σ x from ?_)
  apply Aff.ev_inj hU
  apply RingHom.ext
  intro z
  rw [Aff.act_ev hU,Aff.act_ev hU]
  exact DFunLike.congr_fun hτ z

#print axioms point_lc

section
variable (L : IntermediateField K (AlgebraicClosure K))

abbrev toBase (A : AV K) : A.geometric.G.X.left ⟶ (variety L A).G.X.left :=
  pullback.lift (π A) (A.geometric.G.X.hom ≫ j L Ω) (by
    rw [Category.assoc,show j L Ω ≫ j K L = j K Ω from base_comp K L]
    exact pullback.condition)

@[reassoc]
theorem toBase_fst : toBase L A ≫ projection L A = π A := pullback.lift_fst ..

@[reassoc]
theorem toBase_snd : toBase L A ≫ (variety L A).G.X.hom = A.geometric.G.X.hom ≫ j L Ω :=
  pullback.lift_snd ..

theorem square :
    IsPullback (toBase L A) A.geometric.G.X.hom (variety L A).G.X.hom (j L Ω) := by
  apply IsPullback.of_right _ (toBase_snd L) (IsPullback.of_hasPullback A.G.X.hom (j K L))
  erw [toBase_fst,show j L Ω ≫ j K L = j K Ω from base_comp K L]
  exact IsPullback.of_hasPullback _ _

theorem up_base (a : A.Points) : (up Ω a).left ≫ toBase L A = (up L a).left := by
  apply pullback.hom_ext
  · change (_ ≫ toBase L A) ≫ projection L A = _ ≫ projection L A
    rw [Category.assoc,toBase_fst,up_fst L]
    exact up_fst Ω a
  · change (_ ≫ toBase L A) ≫ (variety L A).G.X.hom =
      (up L a).left ≫ (variety L A).G.X.hom
    rw [Category.assoc,toBase_snd,← Category.assoc,up_hom]
    exact (Category.id_comp (j L Ω)).trans (Over.w (up L a)).symm

theorem compare_eval (u : A.geometric.G.X ⟶ A.geometric.G.X)
    (v : (variety L A).G.X ⟶ (variety L A).G.X)
    (h : u.left ≫ toBase L A = toBase L A ≫ v.left) (x : A.Points) :
    evaluate Ω u x = evaluate L v x := by
  apply Aff.pt_inj
  change ((up Ω x).left ≫ u.left) ≫ π A = ((up L x).left ≫ v.left) ≫ projection L A
  rw [← toBase_fst L,Category.assoc,← Category.assoc u.left,h,
    ← Category.assoc,← Category.assoc (up Ω x).left,up_base]

theorem tag_base {σ : Gal K} (h : σ ∈ L.fixingSubgroup) :
    tag A σ ≫ toBase L A = toBase L A := by
  have e : scalar σ ≫ j L Ω = j L Ω := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    exact (IntermediateField.mem_fixingSubgroup_iff L σ).mp h x.val x.property
  apply pullback.hom_ext
  · change (_ ≫ toBase L A) ≫ projection L A = toBase L A ≫ projection L A
    rw [Category.assoc,toBase_fst,tag_proj]
  · change (_ ≫ toBase L A) ≫ (variety L A).G.X.hom = toBase L A ≫ (variety L A).G.X.hom
    rw [Category.assoc,toBase_snd,tag_hom_assoc,e]

theorem same_base {F : Type} [Field F] (a b : Spec (.of F) ⟶ A.geometric.G.X.left)
    (h : a ≫ toBase L A = b ≫ toBase L A) :
    ∃ σ ∈ L.fixingSubgroup, a ≫ tag A σ = b := by
  obtain ⟨u,hu⟩ := Spec.map_surjective (a ≫ A.geometric.G.X.hom)
  obtain ⟨v,hv⟩ := Spec.map_surjective (b ≫ A.geometric.G.X.hom)
  have e : j L Ω = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) := rfl
  have hvu : Spec.map u ≫ j L Ω = Spec.map v ≫ j L Ω := by
    rw [hu,hv,Category.assoc,Category.assoc,← toBase_snd,
      ← Category.assoc,h,Category.assoc]
  rw [e,← Spec.map_comp,← Spec.map_comp] at hvu
  obtain ⟨σ,hs,hσ⟩ := Continuity.conjugate_embeddings L u.hom v.hom
    (fun z => congr($(Spec.map_injective hvu) z))
  refine ⟨σ,hs,?_⟩
  apply pullback.hom_ext
  · change (a ≫ tag A σ) ≫ π A = b ≫ π A
    rw [Category.assoc,tag_proj,← toBase_fst L,← Category.assoc,h,Category.assoc]
  · change (a ≫ tag A σ) ≫ A.geometric.G.X.hom = b ≫ A.geometric.G.X.hom
    rw [Category.assoc,tag_hom,← Category.assoc,← hu,← hv]
    change Spec.map u ≫ Spec.map _ = Spec.map v
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hσ))

#print axioms same_base

theorem extend_range (A : AV K) : (rep L A).range ≤ (geoRep A).range := by
  rintro _ ⟨u,rfl⟩
  let v := (raw u).hom.hom
  let hp := square (A := A) L
  have e : (toBase L A ≫ v.left) ≫ (variety L A).G.X.hom =
      A.geometric.G.X.hom ≫ j L Ω := by rw [Category.assoc,Over.w,toBase_snd]
  let w : A.geometric.G.X ⟶ A.geometric.G.X :=
    Over.homMk (hp.lift _ _ e) (hp.lift_snd _ _ e)
  apply rep_im Ω w
  intro x
  exact compare_eval L w v (hp.lift_fst _ _ e) x

theorem descend_range [CharZero K] (u : A.geometric.EndRing)
    (h : ∀ σ ∈ L.fixingSubgroup, ∀ x : A.Points,
      geoRep A u (action A σ x) = action A σ (geoRep A u x)) :
    geoRep A u ∈ (rep L A).range := by
  let f := (raw u).hom.hom
  let p := toBase L A
  have hp := (square (A := A) L).flip
  have : Flat p := MorphismProperty.of_isPullback hp (inferInstance : Flat (j L Ω))
  have : Surjective p := MorphismProperty.of_isPullback hp (inferInstance : Surjective (j L Ω))
  have : QuasiCompact p := MorphismProperty.of_isPullback hp (inferInstance : QuasiCompact (j L Ω))
  have : GeometricallyReduced p := MorphismProperty.of_isPullback hp
    (field_red (K := L))
  have : IsLocallyNoetherian A.geometric.G.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.geometric.G.X.hom
  have : IsIntegral A.geometric.G.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton A.geometric.G.X.hom
  have e : (f.left ≫ p) ≫ (variety L A).G.X.hom = p ≫ (variety L A).G.X.hom := by
    unfold p
    rw [Category.assoc,toBase_snd,← Category.assoc,Over.w]
  obtain ⟨g,eg,gw⟩ := descend (variety L A).G.X.hom (variety L A).G.X.hom p (f.left ≫ p)
    e (by
      intro F _ x y eq
      obtain ⟨σ,hs,rfl⟩ := same_base L x y eq
      have ce : tag A σ ≫ f.left = f.left ≫ tag A σ := commutes σ u (h σ hs)
      rw [Category.assoc,← Category.assoc (tag A σ),ce,Category.assoc f.left]
      exact congrArg (fun z => x ≫ f.left ≫ z) (tag_base (A := A) L hs).symm)
  let v : (variety L A).G.X ⟶ (variety L A).G.X := Over.homMk g gw
  apply rep_im L v
  intro x
  exact (compare_eval L f v (Eq.symm eg) x).symm

theorem full_descent [CharZero K] (A : AV K) (h : ∀ σ ∈ L.fixingSubgroup,
    ∀ (u : A.geometric.EndRing) (x : A.Points),
    geoRep A u (action A σ x) = action A σ (geoRep A u x)) :
    Nonempty (A.geometric.EndRing ≃+* (variety L A).EndRing) := by
  have e : (geoRep A).range = (rep L A).range := by
    apply le_antisymm _ (extend_range L A)
    rintro _ ⟨u,rfl⟩
    exact descend_range L u (fun σ hs => h σ hs u)
  have k : Nonempty ((geoRep A).range ≃+* (rep L A).range) := by rw [e]; exact ⟨RingEquiv.refl _⟩
  obtain ⟨k⟩ := k
  have iso {U V : Type} [Ring U] [Ring V] (r : U →+* V) (h : Function.Injective r) :
      Nonempty (U ≃+* r.range) :=
    ⟨RingEquiv.ofBijective r.rangeRestrict
      ⟨fun _ _ eq => h (congrArg Subtype.val eq),r.rangeRestrict_surjective⟩⟩
  obtain ⟨a⟩ := iso (geoRep A) (geo_inj A)
  obtain ⟨b⟩ := iso (rep L A) (rep_inj L A)
  exact ⟨(a.trans k).trans b.symm⟩

#print axioms full_descent
end

open Module UniformBombieriLang.UniformPoints.PointBounds

/-- Only an integral rank bound. The action, field of definition and
descent maps are all constructed below. -/
def IntegralRank : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : AV K), ∃ r : ℕ, r ≤ 4*A.dim^2 ∧
    Nonempty (Basis (Fin r) ℤ A.geometric.EndRing)

theorem field_degree {F : Type} [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F] [Fintype (F ≃ₐ[K] F)] :
    finrank ℚ F = finrank ℚ K * Fintype.card (F ≃ₐ[K] F) := by
  rw [← Module.finrank_mul_finrank ℚ K F,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

theorem descent_of_rank (rank : IntegralRank) : Descent := by
  classical
  intro K _ _ A
  obtain ⟨r,hr,⟨b⟩⟩ := rank K A
  obtain ⟨α,hα⟩ := linear_action (geoRep A) (geo_inj A) (action A)
    act_one act_mul stable_action
  let ev := fun u : A.geometric.EndRing => fun x : A.Points => geoRep A u x
  have inj : Function.Injective ev :=
    fun _ _ e => geo_inj A (AddMonoidHom.ext (fun x => congrFun e x))
  obtain ⟨L,fd,gal,he,⟨equ⟩⟩ := Continuity.field_of_action b α ev inj (fun σ x => action A σ x)
    act_onto point_lc hα
  let _ : NumberField L := NumberField.of_module_finite K L
  have iso := full_descent L A (by
    intro σ hs u x
    have k : α σ = 1 := α.mem_ker.mp (show σ ∈ α.ker by rw [← he]; exact hs)
    have e := hα σ u x
    rw [k] at e
    exact e)
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite _
  let act : (L ≃ₐ[K] L) →* Module.End ℤ A.geometric.EndRing :=
    { toFun := fun s => (equ s).val.toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun u v => by rw [map_mul]; rfl }
  have faithful : Function.Injective act := by
    intro s t e
    apply equ.injective
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun x => DFunLike.congr_fun e x
  refine ⟨L,inferInstance,inferInstance,algebraMap K L,(L ≃ₐ[K] L),inferInstance,
    inferInstance,act,r,faithful,hr,⟨b⟩,?_,dimension_extend A,iso⟩
  apply le_of_eq
  exact field_degree (K := K) (F := L)

#print axioms descent_of_rank

theorem coleman_over_closure (input : Count) (rank : IntegralRank) {g d : ℕ}
    (data : Local.Family g (enlargedDegree g d)) :
    ∃ t : Set RingType, t.Finite ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A : AV K, A.dim ≤ g → represented t A.geometric.EndRing :=
  geometric_coleman input (descent_of_rank rank) data.covers

#print axioms coleman_over_closure
end Coleman.AV.Change
end
