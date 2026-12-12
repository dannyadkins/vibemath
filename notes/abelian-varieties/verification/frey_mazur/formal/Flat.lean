import frey_mazur.formal.Descent
import Mathlib.AlgebraicGeometry.Sites.Fpqc

set_option autoImplicit false
noncomputable section
namespace Coleman.AV
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonObj GrpObj
variable {K : Type} [Field K]

/-- Geometric points detect equality for reduced geometric sources. -/
theorem geom_ext {X Y : Scheme} (i : X ⟶ Spec (.of K)) (j : Y ⟶ Spec (.of K))
    [GeometricallyReduced i] [LocallyOfFiniteType i] [IsSeparated j]
    (f g : X ⟶ Y) (hf : f ≫ j = i) (hg : g ≫ j = i)
    (pt : ∀ t : (base K).left ⟶ X, t ≫ i = (base K).hom → t ≫ f = t ≫ g) :
    f = g := by
  let e := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  let s := pullback.snd i e
  let p := pullback.fst i e
  have : IsReduced (pullback i e) :=
    pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := i)) _ e
  have := LocallyOfFiniteType.jacobsonSpace s
  have : Epi p := Flat.epi_of_flat_of_surjective p
  rw [← cancel_epi p]
  refine ext_of_fromSpecResidueField_eq _ _ j (closedPoints _) ?_ ?_
    (by rw [Category.assoc,Category.assoc,hf,hg])
  · rw [dense_iff_closure_eq,← Set.univ_inter (closedPoints _),
      JacobsonSpace.closure_inter_closedPoints_eq_closure isOpen_univ.isLocallyClosed,closure_univ]
  intro x hx
  change IsClosed {x} at hx
  have h : pointOfClosedPoint s x hx ≫ p ≫ f = pointOfClosedPoint s x hx ≫ p ≫ g := by
    rw [← Category.assoc,← Category.assoc]
    apply pt
    rw [Category.assoc,show p ≫ i = s ≫ e from pullback.condition,← Category.assoc,
      pointOfClosedPoint_comp]
    exact Category.id_comp e
  rw [← cancel_epi (Spec.map (residueFieldIsoBase s x hx).hom)]
  simpa only [pointOfClosedPoint,Category.assoc] using h

theorem reduced_comp {X Y S : Scheme} (f : X ⟶ Y) (g : Y ⟶ S)
    [GeometricallyReduced f] [Flat f]
    [GeometricallyReduced g] [LocallyOfFiniteType g] :
    GeometricallyReduced (f ≫ g) := by
  constructor
  intro k _ y Z u v hp
  let h := IsPullback.of_hasPullback g y
  let z := h.lift (u ≫ f) v (by rw [Category.assoc,hp.w])
  have hh : IsPullback u z f (pullback.fst g y) := hp.of_bot' h
  have : GeometricallyReduced z :=
    MorphismProperty.of_isPullback hh (inferInstance : GeometricallyReduced f)
  have : Flat z := MorphismProperty.of_isPullback hh (inferInstance : Flat f)
  have : IsReduced (pullback g y) :=
    pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := g)) k y
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian z

section
variable {X Y Z : Scheme} (i : X ⟶ Spec (.of K)) (j : Y ⟶ Spec (.of K))
    (l : Z ⟶ Spec (.of K)) [GeometricallyReduced i] [LocallyOfFiniteType i] [IsSeparated l]
    (a : X ⟶ Y) [IsFinite a] [Flat a] [GeometricallyReduced a] [Surjective a]
    (b : X ⟶ Z)

include j in
theorem descend_map (ha : a ≫ j = i) (hb : b ≫ l = i)
    (h : ∀ x y : (base K).left ⟶ X, x ≫ i = (base K).hom →
      y ≫ i = (base K).hom → x ≫ a = y ≫ a → x ≫ b = y ≫ b) :
    ∃ c : Y ⟶ Z, a ≫ c = b ∧ c ≫ l = j := by
  let p := pullback.fst a a
  let q := pullback.snd a a
  have rel : p ≫ a = q ≫ a := pullback.condition
  have eq : p ≫ i = q ≫ i := by rw [← ha,← Category.assoc,rel,Category.assoc]
  have : GeometricallyReduced (p ≫ i) := reduced_comp p i
  have coincide : p ≫ b = q ≫ b := by
    apply geom_ext (p ≫ i) l _ _ (by rw [Category.assoc,hb]) (by rw [Category.assoc,hb,eq])
    intro t ht
    rw [← Category.assoc,← Category.assoc]
    exact h _ _ (by rw [Category.assoc,ht]) (by rw [Category.assoc,← eq,ht])
      (by rw [Category.assoc,Category.assoc,rel])
  have compatible : ∀ {W : Scheme} (x y : W ⟶ X), x ≫ a = y ≫ a → x ≫ b = y ≫ b := by
    intro W x y e
    have he := congrArg (fun z => pullback.lift x y e ≫ z) coincide
    simpa only [p,q,pullback.lift_fst_assoc,pullback.lift_snd_assoc] using he
  refine ⟨EffectiveEpi.desc a b compatible,EffectiveEpi.fac a b compatible,?_⟩
  rw [← cancel_epi a,← Category.assoc,EffectiveEpi.fac,hb,ha]

end

open MonoidalCategory CartesianMonoidalCategory
variable {A B C : AV K}

theorem point_ext (f g : A.G.X ⟶ B.G.X)
    (h : ∀ t : base K ⟶ A.G.X, t ≫ f = t ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply geom_ext A.G.X.hom B.G.X.hom _ _ (Over.w f) (Over.w g)
  intro t ht
  exact congrArg (fun v : base K ⟶ B.G.X => v.left) (h (Over.homMk t ht))

theorem cover_tensor (p : A.Hom C) (sur : Function.Surjective (pts p))
    (z : base K ⟶ C.G.X ⊗ C.G.X) :
    ∃ w : base K ⟶ A.G.X ⊗ A.G.X, w ≫ ((raw p).hom.hom ⊗ₘ (raw p).hom.hom) = z := by
  obtain ⟨x,hx⟩ := sur (Additive.ofMul (z ≫ fst _ _))
  obtain ⟨y,hy⟩ := sur (Additive.ofMul (z ≫ snd _ _))
  refine ⟨lift (Additive.toMul x) (Additive.toMul y),?_⟩
  rw [lift_map]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst]
    exact congrArg Additive.toMul hx
  · rw [lift_snd]
    exact congrArg Additive.toMul hy

theorem desc_mon (p : A.Hom C) (u : A.Hom B) (v : C.G.X ⟶ B.G.X)
    (sur : Function.Surjective (pts p)) (h : (raw p).hom.hom ≫ v = (raw u).hom.hom) :
    IsMonHom v := by
  let a := (raw p).hom.hom
  change a ≫ v = _ at h
  constructor
  · rw [← IsMonHom.one_hom a,Category.assoc,h,IsMonHom.one_hom]
  · apply point_ext (A := product C C) (B := B)
    intro t
    obtain ⟨w,hw⟩ := cover_tensor p sur t
    rw [← hw]
    change (w ≫ (a ⊗ₘ a)) ≫ μ ≫ v = (w ≫ (a ⊗ₘ a)) ≫ (v ⊗ₘ v) ≫ μ
    rw [Category.assoc,← Category.assoc (a ⊗ₘ a),← IsMonHom.mul_hom,Category.assoc,h,
      IsMonHom.mul_hom,Category.assoc w (a ⊗ₘ a),← Category.assoc (a ⊗ₘ a),
      tensorHom_comp_tensorHom,h]

/-- A finite flat surjection with geometrically reduced fibres has the
quotient property tested on geometric points. -/
def Cover (p : A.Hom C) : Prop :=
  SchemeIsogeny p ∧ Flat (raw p).hom.hom.left ∧ GeometricallyReduced (raw p).hom.hom.left

theorem Cover.factor {p : A.Hom C} (hp : Cover p) (u : A.Hom B)
    (h : ∀ x, pts p x = 0 → pts u x = 0) :
    ∃ v : C.Hom B, comp v p = u := by
  obtain ⟨⟨fin,sur⟩,flat,red⟩ := hp
  have equal (x y : A.Points) (eq : pts p x = pts p y) : pts u x = pts u y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub,eq,sub_self])
  obtain ⟨v,hv,vw⟩ := descend_map A.G.X.hom C.G.X.hom B.G.X.hom
    (raw p).hom.hom.left (raw u).hom.hom.left (Over.w _) (Over.w _) (by
      intro x y hx hy he
      let s : A.Points := Additive.ofMul (Over.homMk x hx)
      let t : A.Points := Additive.ofMul (Over.homMk y hy)
      have e : pts p s = pts p t := Additive.toMul.injective (Over.OverMorphism.ext he)
      exact congrArg (fun z : B.Points => (Additive.toMul z).left) (equal s t e))
  let w : C.G.X ⟶ B.G.X := Over.homMk v vw
  have e : (raw p).hom.hom ≫ w = (raw u).hom.hom := Over.OverMorphism.ext hv
  have : IsMonHom w := desc_mon p u w (finite_onto p).2 e
  refine ⟨Additive.ofMul (Grp.homMk w),?_⟩
  apply raw_inj
  exact Grp.hom_ext _ _ e

theorem factors_of_cover (a : ∀ m : ℕ, 0 < m → Cover (m • ident A)) : Factors A B := by
  intro m hm w hw
  obtain ⟨v,hv⟩ := (a m hm).factor w (fun x hx => hw ⟨x,by
    change m • x = 0
    rwa [pts_nsmul,pts_ident] at hx⟩)
  exact ⟨v,by rw [← hv,comp_nsmul,comp_ident]⟩

#print axioms geom_ext
#print axioms descend_map
#print axioms Cover.factor
#print axioms factors_of_cover

/-- No universal property is included. The hypotheses on multiplication
are given directly as properties of morphisms of schemes. -/
structure IsogenyData : Prop where
  multiplication : ∀ (K : Type) [Field K] [NumberField K] (A : AV K) (m : ℕ), 0 < m →
    Cover (m • ident A)
  quotient : ∀ (K : Type) [Field K] [NumberField K] (A : AV K), HasQuotients A
  dimension : ∀ (K : Type) [Field K] [NumberField K] (A B : AV K),
    (product A B).dim ≤ A.dim + B.dim

theorem IsogenyData.basic (h : IsogenyData) : BasicGeometry where
  multiplication K _ _ A m hm := (h.multiplication K A m hm).1
  quotient := h.quotient
  dimension := h.dimension
  factor K _ _ A _ := factors_of_cover (h.multiplication K A)

open UniformBombieriLang.UniformPoints.PointBounds Module

theorem scheme_tate (input : Count) (h : IsogenyData) {g d : ℕ} (data : Local.Family (3*g) d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  Local.scheme_tate input h.basic data

#print axioms scheme_tate
end Coleman.AV
end
