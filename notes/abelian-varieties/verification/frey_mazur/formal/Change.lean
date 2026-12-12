import frey_mazur.formal.Infinitesimal
import frey_mazur.formal.Invariant
import frey_mazur.formal.Glue

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace Coleman.AV.Change
open Coleman.Rel MonObj GrpObj

variable {K : Type} [Field K]

theorem tensor_red {F Ω : Type} [Field F] [Field Ω] [CharZero K] [Algebra K F]
    [Algebra K Ω] [Algebra.IsIntegral K Ω] : _root_.IsReduced (F ⊗[K] Ω) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro C hC
  have : Algebra.FiniteType K C := C.fg_iff_finiteType.mp hC
  have field : IsField C := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  let _ : Field C := field.toField
  have := Algebra.FormallyUnramified.of_isSeparable K C
  exact Algebra.FormallyUnramified.isReduced_of_field F _

theorem field_red {Ω : Type} [Field Ω] [CharZero K] [Algebra K Ω] [Algebra.IsIntegral K Ω] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by
  constructor
  intro F _ y W u v hp
  obtain ⟨φ,rfl⟩ := Spec.map_surjective y
  let _ : Algebra K F := φ.hom.toAlgebra
  have : _root_.IsReduced (F ⊗[K] Ω) := tensor_red
  let e : W ≅ Spec (.of (F ⊗[K] Ω)) :=
    hp.flip.isoPullback ≪≫ pullbackSpecIso K F Ω
  exact isReduced_of_isOpenImmersion e.hom

#print axioms field_red

theorem descend {X Y Z : Scheme.{0}} [AlgebraicGeometry.IsReduced X] [IsLocallyNoetherian X]
    (j : Y ⟶ Spec (.of K)) (l : Z ⟶ Spec (.of K)) [IsSeparated l]
    (q : X ⟶ Y) [Flat q] [Surjective q] [QuasiCompact q] [GeometricallyReduced q]
    (b : X ⟶ Z) (hb : b ≫ l = q ≫ j)
    (h : ∀ (F : Type) [Field F] (x y : Spec (.of F) ⟶ X), x ≫ q = y ≫ q →
      x ≫ b = y ≫ b) :
    ∃ c : Y ⟶ Z, q ≫ c = b ∧ c ≫ l = j := by
  let p := pullback.fst q q
  let r := pullback.snd q q
  have rel : p ≫ q = r ≫ q := pullback.condition
  have : AlgebraicGeometry.IsReduced (pullback q q) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  have same : p ≫ b = r ≫ b := by
    refine ext_of_fromSpecResidueField_eq _ _ l Set.univ dense_univ ?_
      (by rw [Category.assoc,Category.assoc,hb,← Category.assoc,rel,Category.assoc])
    intro t _
    rw [← Category.assoc,← Category.assoc]
    have eq := congrArg (fun z => (pullback q q).fromSpecResidueField t ≫ z) rel
    simp only [← Category.assoc] at eq
    exact h _ _ _ eq
  have compat : ∀ {W : Scheme} (x y : W ⟶ X), x ≫ q = y ≫ q → x ≫ b = y ≫ b := by
    intro W x y e
    have he := congrArg (fun z => pullback.lift x y e ≫ z) same
    simpa only [p,r,pullback.lift_fst_assoc,pullback.lift_snd_assoc] using he
  refine ⟨EffectiveEpi.desc q b compat,EffectiveEpi.fac q b compat,?_⟩
  rw [← cancel_epi q,← Category.assoc,EffectiveEpi.fac,hb]

#print axioms descend

open MonoidalCategory CartesianMonoidalCategory
open TopologicalSpace

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {L : Type} [Field L]
    (t : Spec (.of Ω) ⟶ Spec (.of L))

/-- Any algebraically closed field over the base suffices to test equality. -/
theorem ext_map {X Y : Over (Spec (.of L))} [GeometricallyReduced X.hom]
    [LocallyOfFiniteType X.hom] [IsSeparated Y.hom] (f g : X ⟶ Y)
    (h : ∀ x : Over.mk t ⟶ X, x ≫ f = x ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  let s := pullback.snd X.hom t
  let p := pullback.fst X.hom t
  have : AlgebraicGeometry.IsReduced (pullback X.hom t) :=
    pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := X.hom)) _ t
  have := LocallyOfFiniteType.jacobsonSpace s
  have : Surjective t := by
    obtain ⟨φ,rfl⟩ := Spec.map_surjective t
    infer_instance
  have : Epi p := Flat.epi_of_flat_of_surjective p
  rw [← cancel_epi p]
  refine ext_of_fromSpecResidueField_eq _ _ Y.hom (closedPoints _) ?_ ?_
    (by rw [Category.assoc,Category.assoc,Over.w,Over.w])
  · rw [dense_iff_closure_eq,← Set.univ_inter (closedPoints _),
      JacobsonSpace.closure_inter_closedPoints_eq_closure isOpen_univ.isLocallyClosed,closure_univ]
  intro x hx
  change IsClosed {x} at hx
  have w : (pointOfClosedPoint s x hx ≫ p) ≫ X.hom = t := by
    rw [Category.assoc,show p ≫ X.hom = s ≫ t from pullback.condition,← Category.assoc,
      pointOfClosedPoint_comp,Category.id_comp]
  have he : (pointOfClosedPoint s x hx ≫ p) ≫ f.left =
      (pointOfClosedPoint s x hx ≫ p) ≫ g.left :=
    congrArg Over.Hom.left (h (Over.homMk _ w))
  rw [← cancel_epi (Spec.map (residueFieldIsoBase s x hx).hom)]
  simpa only [pointOfClosedPoint,Category.assoc] using he

variable {A B : AV L}

theorem mon_of_points (f : A.G.X ⟶ B.G.X)
    (h : ∀ x y : Over.mk t ⟶ A.G.X, (x*y) ≫ f = (x ≫ f) * (y ≫ f)) : IsMonHom f := by
  have he : μ ≫ f = (f ⊗ₘ f) ≫ μ := by
    have : GeometricallyReduced (A.G.X ⊗ A.G.X).hom :=
      inferInstanceAs (GeometricallyReduced (product A A).G.X.hom)
    have : LocallyOfFiniteType (A.G.X ⊗ A.G.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (product A A).G.X.hom)
    apply ext_map t
    intro x
    have v := h (x ≫ fst _ _) (x ≫ snd _ _)
    change (lift _ _ ≫ μ) ≫ f = lift _ _ ≫ μ at v
    rw [← lift_map _ _ f f,← comp_lift,lift_fst_snd,Category.comp_id,Category.assoc,
      Category.assoc] at v
    exact v
  constructor
  · let a := η[A.G.X] ≫ f
    have ee : a*a = a := by
      change lift (η ≫ f) (η ≫ f) ≫ μ = _
      rw [← lift_map,Category.assoc,← he,← Category.assoc]
      exact congrArg (fun z => z ≫ f) (_root_.one_mul (1 : 𝟙_ _ ⟶ A.G.X))
    have h1 : a = 1 := mul_left_cancel (ee.trans (_root_.mul_one a).symm)
    exact h1
  · exact he

#print axioms mon_of_points
end

variable (L : Type) [Field L] [Algebra K L] [Algebra L (AlgebraicClosure K)]
    [IsScalarTower K L (AlgebraicClosure K)] {A : AV K}

abbrev j (K L : Type) [Field K] [Field L] [Algebra K L] :=
  Spec.map (CommRingCat.ofHom (algebraMap K L))

abbrev variety (A : AV K) := A.extendField (algebraMap K L)

abbrev src (K L : Type) [Field K] [Field L] [Algebra L (AlgebraicClosure K)] :=
  Over.mk (j L (AlgebraicClosure K))

abbrev projection (A : AV K) : (variety L A).G.X.left ⟶ A.G.X.left :=
  pullback.fst A.G.X.hom (j K L)

theorem base_comp (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)] :
    (src K L).hom ≫ j K L = (base K).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K L (AlgebraicClosure K)).symm

omit [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)] in
theorem proj_w (A : AV K) :
    projection L A ≫ A.G.X.hom = (variety L A).G.X.hom ≫ j K L := pullback.condition

def down (x : src K L ⟶ (variety L A).G.X) : A.Points :=
  Additive.ofMul (Over.homMk (x.left ≫ projection L A) (by
    rw [Category.assoc,proj_w,← Category.assoc,Over.w,base_comp]))

def up (x : A.Points) : src K L ⟶ (variety L A).G.X :=
  Over.homMk (pullback.lift (Additive.toMul x).left (src K L).hom
    ((Over.w _).trans (base_comp K L).symm)) (pullback.lift_snd ..)

theorem up_fst (x : A.Points) : (up L x).left ≫ projection L A = (Additive.toMul x).left :=
  pullback.lift_fst ..

theorem down_up (x : A.Points) : down L (up L x) = x :=
  Additive.toMul.injective (Over.OverMorphism.ext (up_fst L x))

theorem down_inj : Function.Injective (down L (A := A)) := by
  intro x y e
  apply Over.OverMorphism.ext
  exact pullback.hom_ext (congrArg (fun z : A.Points => (Additive.toMul z).left) e)
    ((Over.w x).trans (Over.w y).symm)

theorem up_down (x : src K L ⟶ (variety L A).G.X) : up L (down L x) = x :=
  down_inj L (down_up L _)

section
variable {S T : Scheme.{0}} (f : S ⟶ T) (M : Over T)

set_option backward.isDefEq.respectTransparency false in
theorem pair_fst {U : Over S} {V : Over T} (x y : U ⟶ (Over.pullback f).obj M)
    (a b : V ⟶ M) (e : U.left = V.left)
    (ha : x.left ≫ pullback.fst M.hom f = eqToHom e ≫ a.left)
    (hb : y.left ≫ pullback.fst M.hom f = eqToHom e ≫ b.left) :
    (lift x y).left ≫ (Functor.LaxMonoidal.μ (Over.pullback f) M M).left ≫
      pullback.fst (M ⊗ M).hom f = eqToHom e ≫ (lift a b).left := by
  apply pullback.hom_ext
  · rw [Category.assoc,Category.assoc,Over.μ_pullback_left_fst_fst,
      Over.lift_left,pullback.lift_fst_assoc,ha,Category.assoc,Over.lift_left,pullback.lift_fst]
  · rw [Category.assoc,Category.assoc,Over.μ_pullback_left_fst_snd,
      Over.lift_left,pullback.lift_snd_assoc,hb,Category.assoc,Over.lift_left,pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
theorem mult_fst {U : Over S} {V : Over T} (x y : U ⟶ (Over.pullback f).obj M)
    (a b : V ⟶ M) (m : M ⊗ M ⟶ M) (e : U.left = V.left)
    (ha : x.left ≫ pullback.fst M.hom f = eqToHom e ≫ a.left)
    (hb : y.left ≫ pullback.fst M.hom f = eqToHom e ≫ b.left) :
    (lift x y ≫ Functor.LaxMonoidal.μ (Over.pullback f) M M ≫
      (Over.pullback f).map m).left ≫ pullback.fst M.hom f = eqToHom e ≫ (lift a b ≫ m).left := by
  have hf : ((Over.pullback f).map m).left ≫ pullback.fst M.hom f =
      pullback.fst (M ⊗ M).hom f ≫ m.left := pullback.lift_fst ..
  have h := congrArg (fun z => z ≫ m.left) (pair_fst f M x y a b e ha hb)
  simp only [Category.assoc] at h
  simp only [Over.comp_left,Category.assoc,hf]
  exact h

end

theorem down_mul (x y : src K L ⟶ (variety L A).G.X) :
    down L (x*y) = down L x + down L y := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have h := mult_fst (j K L) A.G.X x y (Additive.toMul (down L x))
    (Additive.toMul (down L y)) μ[A.G.X] rfl (Category.id_comp _).symm (Category.id_comp _).symm
  rw [eqToHom_refl,Category.id_comp] at h
  exact h

#print axioms down_mul

theorem up_add (a b : A.Points) : up L (a+b) = up L a * up L b := by
  apply down_inj L
  rw [down_up,down_mul,down_up,down_up]

def evaluate (v : (variety L A).G.X ⟶ (variety L A).G.X) (a : A.Points) : A.Points :=
  down L (up L a ≫ v)

theorem eval_inj : Function.Injective (evaluate L (A := A)) := by
  intro u v e
  apply ext_map (src K L).hom
  intro x
  have h := down_inj L (congrFun e (down L x))
  simpa only [up_down] using h

theorem mon_of_add (u : (variety L A).G.X ⟶ (variety L A).G.X)
    (h : ∀ x y, evaluate L u (x+y) = evaluate L u x + evaluate L u y) : IsMonHom u := by
  apply mon_of_points (A := variety L A) (B := variety L A) (src K L).hom
  intro x y
  apply down_inj L
  have e := h (down L x) (down L y)
  rw [down_mul]
  simpa only [evaluate,up_add,up_down] using e

def rep (A : AV K) : (variety L A).EndRing →+* AddMonoid.End A.Points where
  toFun u :=
    { toFun := evaluate L (raw u).hom.hom
      map_zero' := by
        have h : ∀ x y : A.Points, evaluate L (raw u).hom.hom (x+y) =
            evaluate L (raw u).hom.hom x + evaluate L (raw u).hom.hom y := by
          intro x y
          unfold evaluate
          rw [up_add,MonObj.mul_comp,down_mul]
        exact add_left_cancel (by simpa only [add_zero] using (h 0 0).symm)
      map_add' := by
        intro x y
        unfold evaluate
        rw [up_add,MonObj.mul_comp,down_mul] }
  map_one' := by
    apply AddMonoidHom.ext; intro x
    change down L (up L x ≫ 𝟙 _) = x
    rw [Category.comp_id,down_up]
  map_mul' u v := by
    apply AddMonoidHom.ext; intro x
    change down L (up L x ≫ (raw v).hom.hom ≫ (raw u).hom.hom) =
      down L (up L (down L (up L x ≫ (raw v).hom.hom)) ≫ (raw u).hom.hom)
    rw [up_down,Category.assoc]
  map_zero' := by
    apply AddMonoidHom.ext; intro x
    change down L (up L x ≫ 1) = 0
    have d := down_mul L (A := A) 1 1
    rw [_root_.one_mul] at d
    rw [MonObj.comp_one]
    exact add_left_cancel (d.symm.trans (add_zero _).symm)
  map_add' u v := by
    apply AddMonoidHom.ext; intro x
    change down L (up L x ≫ ((raw u).hom.hom * (raw v).hom.hom)) = _ + _
    rw [MonObj.comp_mul,down_mul]
    rfl

#print axioms rep

theorem rep_inj (A : AV K) : Function.Injective (rep L A) := by
  intro u v e
  apply raw_inj
  apply Grp.hom_ext
  apply eval_inj L (A := A)
  exact funext (fun x => DFunLike.congr_fun e x)

theorem rep_im (u : (variety L A).G.X ⟶ (variety L A).G.X)
    (v : AddMonoid.End A.Points) (h : ∀ x, evaluate L u x = v x) :
    v ∈ (rep L A).range := by
  have : IsMonHom u := mon_of_add L u (by intros; simp only [h,map_add])
  exact ⟨Additive.ofMul (Grp.homMk u),AddMonoidHom.ext h⟩

#print axioms rep_inj
#print axioms rep_im
end Coleman.AV.Change
end
