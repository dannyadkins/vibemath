import frey_mazur.formal.Fixed

set_option autoImplicit false
noncomputable section
namespace Coleman.AV.ExtensionPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj GrpObj Change

section
variable {k L : Type} [Field k] [Field L] [IsAlgClosed k]
    {X Y : Scheme.{0}}

/-- Every extension-valued point of a finite scheme over an algebraically
closed field factors through a rational point, including for nonreduced X. -/
theorem section_of_finite (f : X ⟶ Spec (.of k)) [IsFinite f] (x : Spec (.of L) ⟶ X) :
    ∃ y : Spec (.of k) ⟶ X, y ≫ f = 𝟙 _ ∧ (x ≫ f) ≫ y = x := by
  let o := IsLocalRing.closedPoint k
  have all : f ⁻¹' {o} = Set.univ := Set.eq_univ_of_forall fun a => Subsingleton.elim (f a) o
  have : DiscreteTopology X := isDiscrete_univ_iff.mp (all ▸ f.isDiscrete_preimage_singleton o)
  let a := x (IsLocalRing.closedPoint L)
  have ha : IsClosed {a} := isClosed_singleton
  refine ⟨pointOfClosedPoint f a ha,pointOfClosedPoint_comp f a ha,?_⟩
  let u := X.descResidueField (Scheme.stalkClosedPointTo x)
  have e : Spec.map u ≫ X.fromSpecResidueField a = x :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X x
  have ew : x ≫ f = Spec.map u ≫ Spec.map (residueFieldIsoBase f a ha).inv := by
    rw [SpecMap_residueFieldIsoBase_inv,← Category.assoc,e]
  rw [ew,pointOfClosedPoint,Category.assoc,← Category.assoc (Spec.map (residueFieldIsoBase f a ha).inv),
    ← Spec.map_comp,Iso.hom_inv_id,Spec.map_id,Category.id_comp,e]

theorem finite_lift (f : X ⟶ Y) [IsFinite f]
    (b : Spec (.of L) ⟶ Spec (.of k)) (x : Spec (.of L) ⟶ X)
    (y : Spec (.of k) ⟶ Y) (h : x ≫ f = b ≫ y) :
    ∃ z : Spec (.of k) ⟶ X, z ≫ f = y ∧ b ≫ z = x := by
  obtain ⟨v,hv,hb⟩ := section_of_finite (pullback.snd f y) (pullback.lift x b h)
  rw [pullback.lift_snd] at hb
  refine ⟨v ≫ pullback.fst f y,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,hv,Category.id_comp]
  · rw [← Category.assoc,hb,pullback.lift_fst]
end

#print axioms section_of_finite
#print axioms finite_lift

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra (AlgebraicClosure K) L]
    {A : AV K}
local notation "Ω" => AlgebraicClosure K

abbrev domain (K L : Type) [Field K] [Field L] [Algebra (AlgebraicClosure K) L] :=
  Over.mk (j (AlgebraicClosure K) L)
abbrev Values (A : AV K) (L : Type) [Field L] [Algebra (AlgebraicClosure K) L] :=
  Additive (domain K L ⟶ A.geometric.G.X)

def extMap (K L : Type) [Field K] [Field L] [Algebra (AlgebraicClosure K) L] :
    domain K L ⟶ src K (AlgebraicClosure K) :=
  Over.homMk (j _ L) (by rw [src_id,Category.comp_id]; rfl)

def includePt (A : AV K) : A.Points →+ Values A L where
  toFun x := Additive.ofMul (extMap K L ≫ up Ω x)
  map_add' a b := congrArg Additive.ofMul (by rw [up_add]; exact MonObj.comp_mul _ (up Ω a) (up Ω b))
  map_zero' := by
    have h : up Ω (0 : A.Points) = 1 := by
      have e := up_add Ω (0 : A.Points) 0
      rw [zero_add] at e
      exact (mul_left_cancel (e.symm.trans (_root_.mul_one _).symm))
    rw [h]
    exact congrArg Additive.ofMul (MonObj.comp_one (extMap K L))

theorem inj (A : AV K) : Function.Injective (includePt L A) := by
  intro x y e
  have : Epi (j Ω L) := Flat.epi_of_flat_of_surjective _
  have h : up Ω x = up Ω y := by
    apply Over.OverMorphism.ext
    rw [← cancel_epi (j Ω L)]
    exact congrArg (fun a : Values A L => (Additive.toMul a).left) e
  exact (down_up Ω x).symm.trans ((congrArg (down Ω) h).trans (down_up Ω y))

def applyEnd (u : A.geometric.EndRing) : Values A L →+ Values A L where
  toFun x := Additive.ofMul (Additive.toMul x ≫ (raw u).hom.hom)
  map_zero' := congrArg Additive.ofMul (MonObj.one_comp (raw u).hom.hom)
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp
    (Additive.toMul x) (Additive.toMul y) (raw u).hom.hom)

def atPt (x : Values A L) : A.geometric.EndRing →+ Values A L where
  toFun u := applyEnd L u x
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one (Additive.toMul x))
  map_add' u v := congrArg Additive.ofMul (MonObj.comp_mul
    (Additive.toMul x) (raw u).hom.hom (raw v).hom.hom)

theorem natural (u : A.geometric.EndRing) (x : A.Points) :
    applyEnd L (A := A) u (includePt L A x) = includePt L A (geoRep A u x) := by
  change Additive.ofMul ((extMap K L ≫ up Ω x) ≫ (raw u).hom.hom) =
    Additive.ofMul (extMap K L ≫ up Ω (down Ω (up Ω x ≫ (raw u).hom.hom)))
  rw [up_down]
  exact congrArg Additive.ofMul (Category.assoc _ _ _)

theorem torsion [CharZero K] (A : AV K) (n : ℕ) (hn : 0 < n)
    (x : Values A L) (h : n • x = 0) : ∃ y, includePt L A y = x := by
  let f := (raw (n • ident A.geometric)).hom.hom
  have hμ : atPt L x (ident A.geometric) = x :=
    congrArg Additive.ofMul (Category.comp_id (Additive.toMul x))
  have w : atPt L x (n • ident A.geometric) = includePt L A 0 := by
    rw [map_nsmul,hμ,h,map_zero]
  have fin : IsFinite f.left := mult_finite A.geometric hn
  have eq : (Additive.toMul x).left ≫ f.left = j Ω L ≫ (up Ω (0 : A.Points)).left :=
    congrArg (fun a : Values A L => (Additive.toMul a).left) w
  obtain ⟨z,hz,hx⟩ := finite_lift f.left _ _ _ eq
  have hw : z ≫ A.geometric.G.X.hom = (src K Ω).hom := by
    have a : f.left ≫ A.geometric.G.X.hom = A.geometric.G.X.hom := Over.w f
    rw [← a,← Category.assoc,hz]
    exact Over.w _
  let v : src K Ω ⟶ (variety Ω A).G.X := Over.homMk z hw
  refine ⟨down Ω v,?_⟩
  change Additive.ofMul (extMap K L ≫ up Ω (down Ω v)) = x
  rw [up_down]
  exact Additive.toMul.injective (Over.OverMorphism.ext hx)

#print axioms inj
#print axioms natural
#print axioms torsion

def repL (A : AV K) : A.geometric.EndRing →+* AddMonoid.End (Values A L) where
  toFun := applyEnd L
  map_zero' := AddMonoidHom.ext fun x => map_zero (atPt L x)
  map_add' a b := AddMonoidHom.ext fun x => map_add (atPt L x) a b
  map_one' := AddMonoidHom.ext fun x =>
    congrArg Additive.ofMul (Category.comp_id (Additive.toMul x))
  map_mul' a b := AddMonoidHom.ext fun x =>
    congrArg Additive.ofMul (Category.assoc (Additive.toMul x) (raw b).hom.hom (raw a).hom.hom).symm

#print axioms repL
end Coleman.AV.ExtensionPoints
end
