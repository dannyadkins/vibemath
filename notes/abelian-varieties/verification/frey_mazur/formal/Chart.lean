import frey_mazur.formal.Infinitesimal
import frey_mazur.formal.Invariant
import frey_mazur.formal.Glue

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace Coleman.AV.Aff
open Coleman.Rel MonObj GrpObj

variable {K : Type} [Field K]

theorem density {S : Type} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    [IsReduced S] {a b : S} (h : ∀ u : S →ₐ[K] AlgebraicClosure K, u a = u b) :
    a = b := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := K)
  apply sub_eq_zero.mp
  change a-b ∈ (⊥ : Ideal S)
  rw [← (Ideal.isRadical_bot (R := S)).radical,Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro I ⟨_,hi⟩
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (S ⧸ I)
  let v : S ⧸ I →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have he := h (v.comp (Ideal.Quotient.mkₐ K I))
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact v.injective he

variable {A B : AV K}

abbrev pt (a : A.Points) := (Additive.toMul a).left

def On (A : AV K) (U : A.G.X.left.Opens) :=
  {x : A.Points // ⊤ ≤ pt x ⁻¹ᵁ U}

variable {U : A.G.X.left.Opens}

def ev (x : On A U) : Γ(A.G.X.left, U) →+* AlgebraicClosure K :=
  value (pt x.val) U x.property

theorem pt_inj : Function.Injective (pt (A := A)) :=
  fun _ _ e => Additive.toMul.injective (Over.OverMorphism.ext e)

theorem ev_inj (hU : IsAffineOpen U) : Function.Injective (ev (A := A) (U := U)) := by
  intro x y e
  apply Subtype.ext
  apply pt_inj
  have eq : read (pt x.val) x.property = read (pt y.val) y.property := CommRingCat.hom_ext e
  rw [← read_spec _ x.property hU, eq, read_spec]

theorem scalars [Algebra K Γ(A.G.X.left, U)] (hU : IsAffineOpen U)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.G.X.left, U))) =
      hU.fromSpec ≫ A.G.X.hom)
    (x : On A U) (a : K) : ev x (algebraMap K Γ(A.G.X.left, U) a) =
      algebraMap K (AlgebraicClosure K) a := by
  have he : Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.G.X.left, U)) ≫
      read (pt x.val) x.property) = (base K).hom := by
    rw [Spec.map_comp,h,read_spec_assoc]
    exact Over.w (Additive.toMul x.val)
  exact congr($(Spec.map_injective he) a)

theorem ev_ext [Algebra K Γ(A.G.X.left, U)] [Algebra.FiniteType K Γ(A.G.X.left, U)]
    (hU : IsAffineOpen U)
    (h : Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.G.X.left, U))) =
      hU.fromSpec ≫ A.G.X.hom)
    (a b : Γ(A.G.X.left, U)) (e : ∀ x : On A U, ev x a = ev x b) : a = b := by
  have : IsIntegral A.G.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.G.X.hom
  apply density (K := K)
  intro u
  let t := CommRingCat.ofHom u.toRingHom
  let z := Spec.map t ≫ hU.fromSpec
  have hz : z ≫ A.G.X.hom = (base K).hom := by
    unfold z
    rw [Category.assoc,← h,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext u.commutes)
  let x : On A U := ⟨Additive.ofMul (Over.homMk z hz),land hU t⟩
  have hu : ev x = u.toRingHom :=
    congrArg CommRingCat.Hom.hom (read_eq (pt x.val) x.property hU t rfl)
  have he := e x
  rw [hu] at he
  exact he

#print axioms ev_ext

abbrev arrow (f : A.Hom B) := (raw f).hom.hom.left

theorem pt_map (f : A.Hom B) (a : A.Points) : pt (pts f a) = pt a ≫ arrow f := rfl

variable (f : A.Hom B) (H : AddSubgroup A.Points) (kill : ∀ h : H, pts f h.val = 0)
    (V : B.G.X.left.Opens)

def pairs : Rel.Pairs (arrow f) (AlgebraicClosure K) where
  rel x y := ∃ (a : A.Points) (h : H), x = pt a ∧ y = pt (a+h.val)
  eq := by
    rintro _ _ ⟨a,h,rfl,rfl⟩
    rw [← pt_map,← pt_map,map_add,kill,add_zero]

def move (h : H) (x : On A (arrow f ⁻¹ᵁ V)) : On A (arrow f ⁻¹ᵁ V) :=
  ⟨x.val+h.val,by
    rw [← Scheme.Hom.comp_preimage,← pt_map,map_add,kill,add_zero]
    exact x.property⟩

theorem val_move (h : H) (x : On A (arrow f ⁻¹ᵁ V)) :
    (move f H kill V h x).val = x.val+h.val := rfl

theorem free (x : On A (arrow f ⁻¹ᵁ V)) : Function.Injective (fun h => move f H kill V h x) := by
  intro h k e
  exact Subtype.ext (add_left_cancel (congrArg Subtype.val e : x.val+h.val = x.val+k.val))

theorem move_zero (x : On A (arrow f ⁻¹ᵁ V)) : move f H kill V 0 x = x :=
  Subtype.ext (add_zero _)

theorem move_add (h k : H) (x : On A (arrow f ⁻¹ᵁ V)) :
    move f H kill V (h+k) x = move f H kill V h (move f H kill V k x) := by
  apply Subtype.ext
  change x.val+(h.val+k.val) = x.val+k.val+h.val
  rw [add_comm h.val,add_assoc]

theorem fixed_iff (s : Γ(A.G.X.left, arrow f ⁻¹ᵁ V)) :
    s ∈ (pairs f H kill).ring V ↔ ∀ h x, ev (move f H kill V h x) s = ev x s := by
  constructor
  · intro he h x
    exact (he _ _ ⟨x.val,h,rfl,rfl⟩ x.property (move f H kill V h x).property).symm
  · rintro he _ _ ⟨a,h,rfl,rfl⟩ hx _
    exact (he h ⟨a,hx⟩).symm

theorem act_symm (σ : Gal K) (x : A.Points) :
    action A σ.symm (action A σ x) = x := by
  apply pt_inj
  let u := CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)
  let v := CommRingCat.ofHom (σ.symm : AlgebraicClosure K →+* AlgebraicClosure K)
  change Spec.map v ≫ Spec.map u ≫ pt x = pt x
  have hu : u ≫ v = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext (fun a => σ.symm_apply_apply a))
  rw [← Category.assoc,← Spec.map_comp,hu,Spec.map_id,Category.id_comp]

def perm (stable : Stable H) (σ : Gal K) : H ≃ H where
  toFun h := ⟨action A σ h.val, stable σ _ h.property⟩
  invFun h := ⟨action A σ.symm h.val, stable σ.symm _ h.property⟩
  left_inv h := Subtype.ext (act_symm σ h.val)
  right_inv h := Subtype.ext (act_symm σ.symm h.val)

def actOn (σ : Gal K) (x : On A U) : On A U :=
  ⟨action A σ x.val, lands_pre (pt x.val) x.property
    (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K))⟩

theorem act_ev (hU : IsAffineOpen U) (σ : Gal K) (x : On A U) (s : Γ(A.G.X.left, U)) :
    ev (actOn σ x) s = σ (ev x s) := by
  let u := CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K)
  exact congr($(read_comp (pt x.val) x.property hU u (actOn σ x).property) s)

theorem equiv_move (ha : IsAffineOpen (arrow f ⁻¹ᵁ V)) (stable : Stable H)
    (σ : Gal K) (x : On A (arrow f ⁻¹ᵁ V)) :
    ∃ y : On A (arrow f ⁻¹ᵁ V), (∀ s, ev y s = σ (ev x s)) ∧
      ∃ e : H ≃ H, ∀ h s, ev (move f H kill V (e h) y) s = σ (ev (move f H kill V h x) s) := by
  refine ⟨actOn σ x,act_ev ha σ x,perm H stable σ,?_⟩
  intro h s
  rw [← act_ev ha]
  have eq : move f H kill V (perm H stable σ h) (actOn σ x) =
      actOn σ (move f H kill V h x) := Subtype.ext ((map_add (action A σ) x.val h.val).symm)
  rw [eq]

#print axioms equiv_move

section
variable (ha : IsAffineOpen (arrow f ⁻¹ᵁ V))
  [Algebra K Γ(A.G.X.left, arrow f ⁻¹ᵁ V)]
  (base_eq : Spec.map (CommRingCat.ofHom (algebraMap K Γ(A.G.X.left, arrow f ⁻¹ᵁ V))) =
      ha.fromSpec ≫ A.G.X.hom)

local notation "Ω₀" => AlgebraicClosure K

/- The universal point on the affine chart over the algebraic closure.
The two restrictions of its specializations give respectively the chosen
point and the identity on the extension field. -/
include base_eq in
theorem specializations :
    ∃ (χ : Spec (.of (Γ(A.G.X.left, arrow f ⁻¹ᵁ V) ⊗[K] Ω₀)) ⟶ Spec (.of K))
      (u : Over.mk χ ⟶ A.G.X) (v : Over.mk χ ⟶ base K), ⊤ ≤ u.left ⁻¹ᵁ arrow f ⁻¹ᵁ V ∧
      ∀ x : On A (arrow f ⁻¹ᵁ V), ∃ (z : base K ⟶ Over.mk χ)
          (e : (Γ(A.G.X.left, arrow f ⁻¹ᵁ V) ⊗[K] Ω₀) →+* Ω₀),
        z.left = Spec.map (CommRingCat.ofHom e) ∧
        z ≫ u = Additive.toMul x.val ∧ z ≫ v = 𝟙 _ ∧
        ∀ b c, e (b ⊗ₜ[K] c) = ev x b * c := by
  let l : Γ(A.G.X.left, arrow f ⁻¹ᵁ V) →ₐ[K] Γ(A.G.X.left, arrow f ⁻¹ᵁ V) ⊗[K] Ω₀ := Algebra.TensorProduct.includeLeft
  let r : Ω₀ →ₐ[K] Γ(A.G.X.left, arrow f ⁻¹ᵁ V) ⊗[K] Ω₀ := Algebra.TensorProduct.includeRight
  let p := Spec.map (CommRingCat.ofHom l.toRingHom)
  let q := Spec.map (CommRingCat.ofHom r.toRingHom)
  let Y := Over.mk (q ≫ (base K).hom)
  let v : Y ⟶ base K := Over.homMk q rfl
  have eq : (p ≫ ha.fromSpec) ≫ A.G.X.hom = Y.hom := by
    rw [Category.assoc,← base_eq]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun a =>
      (l.commutes a).trans (r.commutes a).symm)))
  let u : Y ⟶ A.G.X := Over.homMk (p ≫ ha.fromSpec) eq
  refine ⟨Y.hom,u,v,land ha _,?_⟩
  intro x
  let a : Γ(A.G.X.left, arrow f ⁻¹ᵁ V) →ₐ[K] Ω₀ := ⟨ev x, scalars ha base_eq x⟩
  let e := Algebra.TensorProduct.productMap a (AlgHom.id K Ω₀)
  let t := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he (b : Γ(A.G.X.left, arrow f ⁻¹ᵁ V)) (c : Ω₀) : e (b ⊗ₜ[K] c) = ev x b * c :=
    Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  have hq : t ≫ q = 𝟙 _ := by
    unfold t q
    rw [← Spec.map_comp,← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change e (1 ⊗ₜ[K] c) = c
    rw [he,map_one,_root_.one_mul]
  have hp : t ≫ p = Spec.map (read (pt x.val) x.property) := by
    unfold t p
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change e (b ⊗ₜ[K] 1) = ev x b
    rw [he,_root_.mul_one]
  let z : base K ⟶ Y := Over.homMk t (by
    change t ≫ q ≫ (base K).hom = _
    rw [← Category.assoc,hq,Category.id_comp])
  refine ⟨z,e.toRingHom,rfl,?_,Over.OverMorphism.ext hq,he⟩
  apply Over.OverMorphism.ext
  change t ≫ p ≫ ha.fromSpec = pt x.val
  rw [← Category.assoc,hp,read_spec]

#print axioms specializations

include base_eq in
theorem regular [CharZero K] [Fintype H] (stable : Stable H) :
    ∀ s : Γ(A.G.X.left, arrow f ⁻¹ᵁ V), ∃ t, ∀ x, ev x t = ∑ h : H, ev (move f H kill V h x) s := by
  obtain ⟨χ,u,v,hu,spec⟩ := specializations f V ha base_eq
  choose z e hz zu zv he using spec
  apply Orbit.regular_sum ev (scalars ha base_eq) _ (equiv_move f H kill V ha stable) e he
  intro h s
  let w := u * (v ≫ Additive.toMul h.val)
  have eq : w ≫ (raw f).hom.hom = u ≫ (raw f).hom.hom := by
    have zk : Additive.toMul h.val ≫ (raw f).hom.hom = 1 := congrArg Additive.toMul (kill h)
    unfold w
    rw [MonObj.mul_comp,Category.assoc,zk,MonObj.comp_one,_root_.mul_one]
  have hw : ⊤ ≤ w.left ⁻¹ᵁ arrow f ⁻¹ᵁ V := by
    change ⊤ ≤ (w ≫ (raw f).hom.hom).left ⁻¹ᵁ V
    rw [eq]
    exact hu
  refine ⟨read w.left hw s,?_⟩
  intro x
  have zw : Spec.map (CommRingCat.ofHom (e x)) ≫ w.left = pt (move f H kill V h x).val := by
    rw [← hz]
    change (z x ≫ w).left = _
    unfold w
    rw [MonObj.comp_mul,zu,← Category.assoc,zv,Category.id_comp]
    rfl
  let t := read (pt (move f H kill V h x).val) (move f H kill V h x).property
  have er : t = read w.left hw ≫ CommRingCat.ofHom (e x) := by
    apply read_eq _ _ ha
    rw [Spec.map_comp,Category.assoc,read_spec,zw]
  exact congr($er s)

#print axioms regular
end

variable [CharZero K] [Fintype H] [IsFinite (arrow f)] [FormallyUnramified (arrow f)]

set_option backward.isDefEq.respectTransparency false in
theorem on_affine (stable : Stable H) (hV : IsAffineOpen V) :
    ((pairs f H kill).ring V).subtype.Flat ∧
    ∀ x y : On A (arrow f ⁻¹ᵁ V),
      (∀ s : (pairs f H kill).ring V, ev x s = ev y s) ↔ ∃ h : H, x.val+h.val = y.val := by
  let ha := hV.preimage (arrow f)
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (ha.fromSpec ≫ A.G.X.hom)
  have lf : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  have ft : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp lf
  algebraize [φ.hom]
  let C : Orbit.Chart _ _ _ H :=
    { ev := ev (U := arrow f ⁻¹ᵁ V) (A := A)
      ext := ev_ext ha hφ
      separate := ev_inj ha
      move := move f H kill V
      free := free f H kill V
      zero := move_zero f H kill V
      add := move_add f H kill V
      regular := regular f H kill V ha hφ stable }
  have fixe : (pairs f H kill).ring V = Orbit.fixed C :=
    Subring.ext (fixed_iff f H kill V)
  have fin := (arrow f).finite_app _ hV
  have un := (arrow f).formallyUnramified_appLE hV ha le_rfl
  rw [Scheme.Hom.appLE_eq_app] at un
  algebraize [((arrow f).app V).hom]
  have over : ∀ r, algebraMap Γ(B.G.X.left, V) Γ(A.G.X.left, arrow f ⁻¹ᵁ V) r ∈
      Orbit.fixed C := by rw [← fixe]; exact (pairs f H kill).over V
  rw [fixe]
  refine ⟨Orbit.flat C Γ(B.G.X.left, V) over,?_⟩
  intro x y
  exact ((Orbit.splitting C Γ(B.G.X.left, V) over).2 x y).trans
    (exists_congr fun h => Subtype.ext_iff)

#print axioms on_affine

omit [CharZero K] [Fintype H] [IsFinite (arrow f)] [FormallyUnramified (arrow f)] in
theorem chart_point (a : A.Points) :
    ∃ V : B.G.X.left.affineOpens, ⊤ ≤ pt a ⁻¹ᵁ arrow f ⁻¹ᵁ V.1 := by
  let p : PrimeSpectrum (AlgebraicClosure K) := Classical.arbitrary _
  obtain ⟨W,hW,m,_⟩ := exists_isAffineOpen_mem_and_subset
    (show arrow f (pt a p) ∈ (⊤ : B.G.X.left.Opens) from trivial)
  refine ⟨⟨W,hW⟩,?_⟩
  intro t _
  have et : t = p := Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) t p
  rw [et]
  exact m

theorem point_iff (stable : Stable H) (a b : A.Points) :
    pt a ≫ (pairs f H kill).q = pt b ≫ (pairs f H kill).q ↔ b-a ∈ H := by
  obtain ⟨W,hW⟩ := chart_point f a
  let D := pairs f H kill
  constructor
  · intro e
    have eq : pt a ≫ arrow f = pt b ≫ arrow f := by
      rw [← D.q_r,← Category.assoc,← Category.assoc,e]
    have hb : ⊤ ≤ pt b ⁻¹ᵁ arrow f ⁻¹ᵁ W.1 := by
      rw [← Scheme.Hom.comp_preimage,← eq]
      exact hW
    have same := (D.point_eq W _ _ hW hb).mp e
    obtain ⟨h,hh⟩ := ((on_affine f H kill W.1 stable W.2).2 ⟨a,hW⟩ ⟨b,hb⟩).mp same
    change a+h.val = b at hh
    rw [← hh,add_sub_cancel_left]
    exact h.property
  · intro mem
    let h : H := ⟨b-a,mem⟩
    have eq : a+h.val = b := by change a + (b-a) = b; abel
    have hb : ⊤ ≤ pt b ⁻¹ᵁ arrow f ⁻¹ᵁ W.1 := by
      rw [← eq]
      exact (move f H kill W.1 h ⟨a,hW⟩).property
    apply (D.point_eq W _ _ hW hb).mpr
    intro s
    exact s.property _ _ ⟨a,h,rfl,by rw [eq]⟩ hW hb

#print axioms point_iff

section
variable {X Y Z : Scheme}

theorem integral_desc (g : X ⟶ Y) [Flat g] [Surjective g] [IsIntegral X] :
    IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨Function.Surjective.irreducibleSpace g.continuous g.surjective,?_⟩
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  apply isReduced_of_injective (g.stalkMap x).hom
  algebraize [(g.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap g x) (g.toLRSHom.prop x)
  exact (show (g.stalkMap x).hom.FaithfullyFlat from this).injective

theorem geom_integral_desc (g : X ⟶ Y) (l : Y ⟶ Z) [Flat g] [Surjective g]
    [GeometricallyIntegral (g ≫ l)] : GeometricallyIntegral l := by
  constructor
  intro k _ y W u v hp
  have : IsIntegral (pullback g u) :=
    GeometricallyIntegral.geometrically_isIntegral (f := g ≫ l) y _ _
      ((IsPullback.of_hasPullback g u).paste_vert hp)
  exact integral_desc (pullback.snd g u)

#print axioms geom_integral_desc
end

/-- A finite flat cover together with its equivalence relation on
geometric points, before descending the group structure. -/
structure Space (A : AV K) (H : AddSubgroup A.Points) where
  Y : Over (Spec (.of K))
  q : A.G.X ⟶ Y
  proper : IsProper Y.hom
  integral : GeometricallyIntegral Y.hom
  finite : IsFinite q.left
  flat : Flat q.left
  surj : Surjective q.left
  unram : FormallyUnramified q.left
  eq : ∀ a b : A.Points, Additive.toMul a ≫ q = Additive.toMul b ≫ q ↔ b-a ∈ H

include kill in
theorem prequotient (stable : Stable H) : Nonempty (Space A H) := by
  let D := pairs f H kill
  have : IsLocallyNoetherian B.G.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian B.G.X.hom
  have : IsFinite D.r := D.finite_r IsLocallyNoetherian.component_noetherian
  have : Flat D.q := D.flat (fun U => (on_affine f H kill U.1 stable U.2).1)
  have : FormallyUnramified (D.q ≫ D.r) := by rw [D.q_r]; infer_instance
  let Y := Over.mk (D.r ≫ B.G.X.hom)
  have w : D.q ≫ Y.hom = A.G.X.hom := by
    change D.q ≫ D.r ≫ _ = _
    rw [← Category.assoc,D.q_r]
    exact Over.w (raw f).hom.hom
  have : GeometricallyIntegral (D.q ≫ Y.hom) := by rw [w]; infer_instance
  let p : A.G.X ⟶ Y := Over.homMk D.q w
  have prop : IsProper Y.hom := by change IsProper (D.r ≫ B.G.X.hom); infer_instance
  refine ⟨⟨Y,p,prop,geom_integral_desc D.q Y.hom,show IsFinite D.q by infer_instance,
    show Flat D.q by infer_instance, show Surjective D.q by infer_instance,
    FormallyUnramified.of_comp D.q D.r,?_⟩⟩
  intro a b
  refine Iff.trans ?_ (point_iff f H kill stable a b)
  exact ⟨fun h => congrArg Over.Hom.left h,fun h => Over.OverMorphism.ext h⟩

theorem space_of_stable (stable : Stable H) : Nonempty (Space A H) := by
  let n := Fintype.card H
  have pos : 0 < n := Fintype.card_pos
  let p := n • ident A
  have : IsFinite (arrow p) := mult_finite A pos
  have : FormallyUnramified (arrow p) := mult_unramified A pos
  have van (h : H) : pts p h.val = 0 := by
    unfold p
    rw [pts_nsmul,pts_ident]
    exact congrArg Subtype.val (card_nsmul_eq_zero (x := h))
  exact prequotient p H van stable

#print axioms space_of_stable
end Coleman.AV.Aff
end
