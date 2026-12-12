import frey_mazur.formal.Galois

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj GrpObj
namespace Coleman.AV.Change
variable {K : Type} [Field K] {A : AV K}

def ground (A : AV K) : A.EndRing →+* AddMonoid.End A.Points where
  toFun f := pts f
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    exact congrArg Additive.ofMul (Category.comp_id (Additive.toMul x))
  map_mul' x y := AddMonoidHom.ext (pts_comp x y)
  map_zero' := AddMonoidHom.ext (fun x => map_zero (AV.evaluate x))
  map_add' x y := AddMonoidHom.ext (fun z => map_add (AV.evaluate z) x y)

theorem ground_inj (A : AV K) : Function.Injective (ground A) := by
  intro f g e
  apply raw_inj
  apply Grp.hom_ext
  apply point_ext (A := A) (B := A)
  intro x
  exact congrArg Additive.toMul (DFunLike.congr_fun e (Additive.ofMul x))

local notation "Ω" => AlgebraicClosure K

theorem along_proj (u : A.geometric.G.X ⟶ A.geometric.G.X)
    (v : A.G.X ⟶ A.G.X)
    (h : u.left ≫ π A = π A ≫ v.left) (x : A.Points) :
    evaluate Ω u x = Additive.ofMul (Additive.toMul x ≫ v) := by
  apply Aff.pt_inj
  change ((up Ω x).left ≫ u.left) ≫ π A = (Additive.toMul x).left ≫ v.left
  rw [Category.assoc,h,← Category.assoc]
  exact congrArg (fun z => z ≫ v.left) (up_fst Ω x)

theorem embed_range (A : AV K) : (ground A).range ≤ (geoRep A).range := by
  rintro _ ⟨u,rfl⟩
  let v := (raw u).hom.hom
  let hp := IsPullback.of_hasPullback A.G.X.hom (j K Ω)
  have e : (π A ≫ v.left) ≫ A.G.X.hom = A.geometric.G.X.hom ≫ j K Ω := by
    rw [Category.assoc,Over.w]
    exact pullback.condition
  let w : A.geometric.G.X ⟶ A.geometric.G.X :=
    Over.homMk (hp.lift _ _ e) (hp.lift_snd _ _ e)
  apply rep_im Ω w
  exact along_proj w v (hp.lift_fst _ _ e)

theorem exists_embedding (A : AV K) : ∃ i : A.EndRing →+* A.geometric.EndRing,
    Function.Injective i ∧ ∀ u, geoRep A (i u) = ground A u := by
  let ρ := geoRep A
  let k := RingEquiv.ofBijective ρ.rangeRestrict
    ⟨fun _ _ eq => geo_inj A (congrArg Subtype.val eq),ρ.rangeRestrict_surjective⟩
  let h : A.EndRing →+* ρ.range :=
    (ground A).codRestrict ρ.range (fun u => embed_range A ⟨u,rfl⟩)
  let i := k.symm.toRingHom.comp h
  have hi (u : A.EndRing) : geoRep A (i u) = ground A u :=
    congrArg Subtype.val (k.apply_symm_apply (h u))
  exact ⟨i,fun u v e => ground_inj A (by rw [← hi,← hi v,e]),hi⟩

#print axioms exists_embedding

theorem fibre {F : Type} [Field F] (x y : Spec (.of F) ⟶ A.geometric.G.X.left)
    (e : x ≫ π A = y ≫ π A) : ∃ σ : Gal K, x ≫ tag A σ = y := by
  let L : IntermediateField K Ω := ⊥
  have h : x ≫ toBase L A = y ≫ toBase L A := by
    apply pullback.hom_ext
    · change (_ ≫ _) ≫ projection L A = (_ ≫ _) ≫ projection L A
      rw [Category.assoc,Category.assoc,toBase_fst,e]
    · change (_ ≫ _) ≫ (variety L A).G.X.hom = (_ ≫ _) ≫ (variety L A).G.X.hom
      rw [Category.assoc,Category.assoc,toBase_snd,← Category.assoc,← Category.assoc]
      obtain ⟨u,hu⟩ := Spec.map_surjective (x ≫ A.geometric.G.X.hom)
      obtain ⟨v,hv⟩ := Spec.map_surjective (y ≫ A.geometric.G.X.hom)
      have hvu : Spec.map u ≫ j K Ω = Spec.map v ≫ j K Ω := by
        have he : π A ≫ A.G.X.hom = A.geometric.G.X.hom ≫ j K Ω := pullback.condition
        rw [hu,hv,Category.assoc,Category.assoc,← he,← Category.assoc]
        exact congrArg (fun z => z ≫ A.G.X.hom) e |>.trans (Category.assoc _ _ _)
      unfold j at hvu ⊢
      rw [← Spec.map_comp,← Spec.map_comp] at hvu
      rw [← hu,← hv,← Spec.map_comp,← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      have m : a.val ∈ (⊥ : IntermediateField K Ω) := a.property
      obtain ⟨t,ht⟩ := IntermediateField.mem_bot.mp m
      change u.hom a.val = v.hom a.val
      rw [← ht]
      exact congr($(Spec.map_injective hvu) t)
  obtain ⟨σ,_,hs⟩ := same_base L x y h
  exact ⟨σ,hs⟩

theorem fixed_range [CharZero K] (u : A.geometric.EndRing)
    (h : ∀ σ : Gal K, ∀ x : A.Points,
      geoRep A u (action A σ x) = action A σ (geoRep A u x)) :
    geoRep A u ∈ (ground A).range := by
  let f := (raw u).hom.hom
  let p := π A
  have hp := (IsPullback.of_hasPullback A.G.X.hom (j K Ω)).flip
  have : Flat p := MorphismProperty.of_isPullback hp (inferInstance : Flat (j K Ω))
  have : Surjective p := MorphismProperty.of_isPullback hp (inferInstance : Surjective (j K Ω))
  have : QuasiCompact p := MorphismProperty.of_isPullback hp (inferInstance : QuasiCompact (j K Ω))
  have : GeometricallyReduced p := MorphismProperty.of_isPullback hp (field_red (K := K))
  have : IsLocallyNoetherian A.geometric.G.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian A.geometric.G.X.hom
  have : IsIntegral A.geometric.G.X.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton A.geometric.G.X.hom
  have e : (f.left ≫ p) ≫ A.G.X.hom = p ≫ A.G.X.hom := by
    have eq : p ≫ A.G.X.hom = A.geometric.G.X.hom ≫ j K Ω := pullback.condition
    rw [Category.assoc,eq,← Category.assoc,Over.w]
  obtain ⟨g,eg,gw⟩ := descend A.G.X.hom A.G.X.hom p (f.left ≫ p) e (by
    intro F _ x y eq
    obtain ⟨σ,rfl⟩ := fibre x y eq
    have ce : tag A σ ≫ f.left = f.left ≫ tag A σ := commutes σ u (h σ)
    rw [Category.assoc,← Category.assoc (tag A σ),ce,Category.assoc f.left]
    exact congrArg (fun z => x ≫ f.left ≫ z) (tag_proj (A := A) σ).symm)
  let v : A.G.X ⟶ A.G.X := Over.homMk g gw
  have coord (x : A.Points) : geoRep A u x = Additive.ofMul (Additive.toMul x ≫ v) :=
    along_proj f v (Eq.symm eg) x
  have : IsMonHom v := by
    apply mon_of_points (A := A) (B := A) (base K).hom
    intro x y
    let a : A.Points := Additive.ofMul x
    let b : A.Points := Additive.ofMul y
    have H := map_add (geoRep A u) a b
    rw [coord,coord,coord] at H
    exact congrArg Additive.toMul H
  exact ⟨Additive.ofMul (Grp.homMk v),AddMonoidHom.ext fun x => (coord x).symm⟩

#print axioms fixed_range

theorem ring_action (A : AV K) : ∃ α : Gal K →* RingAut A.geometric.EndRing,
    ∀ g u x, geoRep A (α g u) (action A g x) = action A g (geoRep A u x) := by
  obtain ⟨a,ha⟩ := linear_action (geoRep A) (geo_inj A) (action A)
    act_one act_mul stable_action
  have mult (g : Gal K) (u v : A.geometric.EndRing) :
      a g (u*v) = a g u * a g v := by
    apply geo_inj A
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := act_onto g x
    rw [ha,map_mul,map_mul]
    change action A g (geoRep A u (geoRep A v x)) =
      geoRep A (a g u) (geoRep A (a g v) (action A g x))
    rw [ha,ha]
  let b : Gal K → RingAut A.geometric.EndRing := fun g =>
    { toEquiv := (a g).toEquiv
      map_add' := map_add (a g)
      map_mul' := mult g }
  let α : Gal K →* RingAut A.geometric.EndRing :=
    { toFun := b
      map_one' := by
        apply RingEquiv.ext
        intro u
        change a 1 u = u
        rw [map_one]
        rfl
      map_mul' := by
        intro g h
        apply RingEquiv.ext
        intro u
        change a (g*h) u = a g (a h u)
        rw [map_mul]
        rfl }
  exact ⟨α,ha⟩

theorem fixed_ring [CharZero K] (A : AV K) :
    ∃ (i : A.EndRing →+* A.geometric.EndRing)
      (α : Gal K →* RingAut A.geometric.EndRing),
      Function.Injective i ∧
      (∀ u, geoRep A (i u) = ground A u) ∧
      (∀ g u x, geoRep A (α g u) (action A g x) = action A g (geoRep A u x)) ∧
      ∀ v, (∀ g, α g v = v) ↔ ∃ y, i y = v := by
  obtain ⟨i,inj,hi⟩ := exists_embedding A
  obtain ⟨α,hα⟩ := ring_action A
  refine ⟨i,α,inj,hi,hα,fun v => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨y,e⟩ := fixed_range v (by
      intro g x
      have q := hα g v x
      rw [h g] at q
      exact q)
    exact ⟨y,geo_inj A ((hi y).trans e)⟩
  · rintro ⟨y,rfl⟩ g
    apply geo_inj A
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := act_onto g x
    rw [hα,hi]
    exact action_pts g y x

#print axioms ring_action
#print axioms fixed_ring

open Module

theorem rank_of_representation
    (mat : ∀ (F : Type) [Field F] [NumberField F] (Z : AV F),
      ∃ ρ : Z.geometric.EndRing →+ Rect (2*Z.dim) (2*Z.dim), Function.Injective ρ) :
    IntegralRank := by
  intro F _ _ Z
  obtain ⟨ρ,inj⟩ := mat F Z
  obtain ⟨r,⟨b⟩⟩ := matrix_basis ρ inj
  let _ := Module.Free.of_basis b
  let _ := Module.Finite.of_basis b
  have e := LinearMap.finrank_le_finrank_of_injective (f := ρ.toIntLinearMap) inj
  rw [Module.finrank_eq_card_basis b,Fintype.card_fin] at e
  refine ⟨r,e.trans ?_,⟨b⟩⟩
  simp only [Rect,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin]
  exact le_of_eq (by ring)

#print axioms rank_of_representation
end Coleman.AV.Change
end
