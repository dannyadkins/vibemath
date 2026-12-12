import frey_mazur.formal.Chart

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
namespace Coleman.AV
variable {K : Type} [Field K]

namespace Aff
set_option backward.isDefEq.respectTransparency.types false
section
variable {S : Scheme} {X Y Z W : Over S} (f : X ⟶ Y) (g : Z ⟶ W)

theorem left_square (V : Over S) :
    IsPullback (pullback.snd V.hom X.hom) (V ◁ f).left f.left (pullback.snd V.hom Y.hom) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback V.hom Y.hom).flip
  · simp only [Over.whiskerLeft_left_fst,Over.w]
    exact (IsPullback.of_hasPullback _ _).flip
  · simp

theorem right_square (V : Over S) :
    IsPullback (pullback.fst X.hom V.hom) (f ▷ V).left f.left (pullback.fst Y.hom V.hom) := by
  apply IsPullback.of_bot _ _ (IsPullback.of_hasPullback Y.hom V.hom)
  · simp only [Over.whiskerRight_left_snd,Over.w]
    exact IsPullback.of_hasPullback _ _
  · simp

theorem tensor_prop (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (hf : P f.left) (hg : P g.left) :
    P (f ⊗ₘ g).left := by
  rw [tensorHom_def,Over.comp_left]
  exact MorphismProperty.comp_mem P _ _ (MorphismProperty.of_isPullback (right_square f Z) hf)
    (MorphismProperty.of_isPullback (left_square g Y) hg)
end

section
variable {S : Scheme} {X Y Z W : Over S} (f : X ⟶ Y) (g : Z ⟶ W)

theorem epi_tensor (hf : Flat f.left) (sf : Surjective f.left)
    (hg : Flat g.left) (sg : Surjective g.left) : Epi (f ⊗ₘ g) := by
  have := tensor_prop f g @Flat hf hg
  have := tensor_prop f g @Surjective sf sg
  have := Flat.epi_of_flat_of_surjective (f ⊗ₘ g).left
  exact Over.epi_of_epi_left _

end

section
variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {X Y : C} [GrpObj X] (q : X ⟶ Y) [Epi q]
    [Epi ((q ⊗ₘ q) ⊗ₘ q)] [Epi (𝟙 (𝟙_ C) ⊗ₘ q)] [Epi (q ⊗ₘ 𝟙 (𝟙_ C))]
    (m : Y ⊗ Y ⟶ Y) (i : Y ⟶ Y)
    (hm : (q ⊗ₘ q) ≫ m = μ ≫ q) (hi : q ≫ i = ι ≫ q)

/-- Transport the identities by cancellation, before placing a group
structure on the target. -/
@[instance_reducible] def law : GrpObj Y where
  one := η[X] ≫ q
  mul := m
  inv := i
  one_mul := by
    rw [← cancel_epi (𝟙 (𝟙_ C) ⊗ₘ q),← tensorHom_id,tensorHom_comp_tensorHom_assoc,
      Category.id_comp,Category.comp_id]
    have e : (η[X] ≫ q) ⊗ₘ q = (η[X] ▷ X) ≫ (q ⊗ₘ q) := by
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp]
    rw [e,Category.assoc,hm,MonObj.one_mul_assoc,id_tensorHom,leftUnitor_naturality]
  mul_one := by
    rw [← cancel_epi (q ⊗ₘ 𝟙 (𝟙_ C)),← id_tensorHom,tensorHom_comp_tensorHom_assoc,
      Category.id_comp,Category.comp_id]
    have e : q ⊗ₘ (η[X] ≫ q) = (X ◁ η[X]) ≫ (q ⊗ₘ q) := by
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp]
    rw [e,Category.assoc,hm,MonObj.mul_one_assoc,tensorHom_id,rightUnitor_naturality]
  mul_assoc := by
    rw [← cancel_epi ((q ⊗ₘ q) ⊗ₘ q),associator_naturality_assoc,← tensorHom_id,
      ← id_tensorHom,tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,
      Category.comp_id,hm]
    have e : (μ[X] ≫ q) ⊗ₘ q = (μ[X] ▷ X) ≫ (q ⊗ₘ q) := by
      rw [← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp]
    have e' : q ⊗ₘ (μ[X] ≫ q) = (X ◁ μ[X]) ≫ (q ⊗ₘ q) := by
      rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp]
    rw [e,e',Category.assoc,Category.assoc (X ◁ μ[X]),hm,MonObj.mul_assoc_assoc]
  left_inv := by
    rw [← cancel_epi q,comp_lift_assoc,hi,Category.comp_id,comp_toUnit_assoc]
    have e : lift (ι[X] ≫ q) q = lift ι[X] (𝟙 X) ≫ (q ⊗ₘ q) := by
      rw [lift_map,Category.id_comp]
    rw [e,Category.assoc,hm,GrpObj.left_inv_assoc]
  right_inv := by
    rw [← cancel_epi q,comp_lift_assoc,hi,Category.comp_id,comp_toUnit_assoc]
    have e : lift q (ι[X] ≫ q) = lift (𝟙 X) ι[X] ≫ (q ⊗ₘ q) := by
      rw [lift_map,Category.id_comp]
    rw [e,Category.assoc,hm,GrpObj.right_inv_assoc]
end

section
variable {X Y Z : Over (Spec (.of K))}

theorem descend (a : X ⟶ Y) (b : X ⟶ Z) [GeometricallyReduced X.hom]
    [LocallyOfFiniteType X.hom] [IsSeparated Z.hom]
    (fin : IsFinite a.left) (fl : Flat a.left) (su : Surjective a.left)
    (un : FormallyUnramified a.left)
    (h : ∀ x y : base K ⟶ X, x ≫ a = y ≫ a → x ≫ b = y ≫ b) :
    ∃ c : Y ⟶ Z, a ≫ c = b := by
  have := geom_reduced_unram a.left
  obtain ⟨v,hv,vw⟩ := descend_map X.hom Y.hom Z.hom a.left b.left (Over.w a) (Over.w b)
    (fun x y hx hy he => congrArg Over.Hom.left
      (h (Over.homMk x hx) (Over.homMk y hy) (Over.OverMorphism.ext he)))
  exact ⟨Over.homMk v vw,Over.OverMorphism.ext hv⟩

end

variable {A : AV K} {H : AddSubgroup A.Points} (T : Space A H)

theorem inverse_map :
    ∃ i : T.Y ⟶ T.Y, T.q ≫ i = ι ≫ T.q := by
  have := T.proper
  apply descend T.q (ι ≫ T.q) T.finite T.flat T.surj T.unram
  intro x y eq
  rw [← Category.assoc,← Category.assoc]
  let a : A.Points := Additive.ofMul x
  let b : A.Points := Additive.ofMul y
  have e := (T.eq a b).mp eq
  apply (T.eq (-a) (-b)).mpr
  rw [neg_sub_neg]
  exact neg_sub b a ▸ H.neg_mem e

theorem mult_map :
    ∃ m : T.Y ⊗ T.Y ⟶ T.Y, (T.q ⊗ₘ T.q) ≫ m = μ ≫ T.q := by
  have := T.proper
  have : GeometricallyReduced (A.G.X ⊗ A.G.X).hom :=
    inferInstanceAs (GeometricallyReduced (product A A).G.X.hom)
  have : LocallyOfFiniteType (A.G.X ⊗ A.G.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (product A A).G.X.hom)
  apply descend (T.q ⊗ₘ T.q) (μ ≫ T.q)
    (tensor_prop _ _ @IsFinite T.finite T.finite)
    (tensor_prop _ _ @Flat T.flat T.flat)
    (tensor_prop _ _ @Surjective T.surj T.surj)
    (tensor_prop _ _ @FormallyUnramified T.unram T.unram)
  intro x y eq
  let a (t : base K ⟶ A.G.X ⊗ A.G.X) : A.Points := Additive.ofMul (t ≫ fst _ _)
  let b (t : base K ⟶ A.G.X ⊗ A.G.X) : A.Points := Additive.ofMul (t ≫ snd _ _)
  have ea : Additive.toMul (a x) ≫ T.q = Additive.toMul (a y) ≫ T.q := by
    simpa [a,b] using congrArg (fun v => v ≫ fst _ _) eq
  have eb : Additive.toMul (b x) ≫ T.q = Additive.toMul (b y) ≫ T.q := by
    simpa [a,b] using congrArg (fun v => v ≫ snd _ _) eq
  have fac (t : base K ⟶ A.G.X ⊗ A.G.X) : Additive.toMul (a t + b t) = t ≫ μ := by
    change lift (t ≫ fst _ _) (t ≫ snd _ _) ≫ μ = _
    rw [← comp_lift,lift_fst_snd,Category.comp_id]
  rw [← Category.assoc,← Category.assoc,← fac,← fac]
  apply (T.eq _ _).mpr
  rw [add_sub_add_comm]
  exact H.add_mem ((T.eq _ _).mp ea) ((T.eq _ _).mp eb)

#print axioms inverse_map
#print axioms mult_map

include T in
theorem quotient_of_space :
    ∃ (Q : AV K) (p : A.Hom Q), Cover p ∧ FormallyUnramified (raw p).hom.hom.left ∧
      ∀ a b, pts p a = pts p b ↔ b-a ∈ H := by
  have := T.flat
  have := T.surj
  have := Flat.epi_of_flat_of_surjective T.q.left
  have : Epi T.q := Over.epi_of_epi_left _
  have : Epi ((T.q ⊗ₘ T.q) ⊗ₘ T.q) := epi_tensor _ _
    (tensor_prop _ _ @Flat T.flat T.flat) (tensor_prop _ _ @Surjective T.surj T.surj)
    T.flat T.surj
  let I := 𝟙 (𝟙_ (Over (Spec (.of K))))
  have fi : Flat I.left := by change Flat (𝟙 _); infer_instance
  have si : Surjective I.left := by change Surjective (𝟙 _); infer_instance
  have : Epi (I ⊗ₘ T.q) := epi_tensor _ _ fi si T.flat T.surj
  have : Epi (T.q ⊗ₘ I) := epi_tensor _ _ T.flat T.surj fi si
  obtain ⟨i,hi⟩ := inverse_map T
  obtain ⟨m,hm⟩ := mult_map T
  let _ : GrpObj T.Y := law T.q m i hm hi
  have : IsMonHom T.q := ⟨rfl,hm.symm⟩
  let Q : AV K := ⟨Grp.mk T.Y,T.proper,T.integral⟩
  let p : A.Hom Q := Additive.ofMul (Grp.homMk T.q)
  have := T.finite
  have := T.unram
  refine ⟨Q,p,⟨⟨T.finite,T.surj⟩,T.flat,geom_reduced_unram T.q.left⟩,T.unram,?_⟩
  intro a b
  exact Iff.trans Additive.toMul.injective.eq_iff.symm (T.eq a b)

#print axioms quotient_of_space
end Aff

/-- Quotient by any finite subgroup of geometric points stable under
all automorphisms of the algebraic closure over the base. -/
theorem has_quotients [CharZero K] (A : AV K) : HasQuotients A := by
  intro H fin stable
  let _ : Fintype H := fin.fintype
  obtain ⟨T⟩ := Aff.space_of_stable H stable
  obtain ⟨Q,p,hp,_,eq⟩ := Aff.quotient_of_space T
  refine ⟨Q,p,hp.1.1,hp.1.2,?_⟩
  intro b
  simpa only [map_zero,sub_zero,eq_comm (a := (0 : Q.Points))] using eq 0 b

#print axioms has_quotients

open UniformBombieriLang.UniformPoints.PointBounds Module

theorem uniform_scheme_tate (input : Count) {g d : ℕ} (data : Local.Family (3*g) d) :
    ∃ D : ℕ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K ≤ d → ∀ A B : AV K, A.dim ≤ g → B.dim ≤ g →
      ∀ n : ℕ, 0 < n → SchemeTateAt D n A B :=
  tate_of_finite_quotients input data (fun _ _ _ => has_quotients)

#print axioms uniform_scheme_tate
end Coleman.AV
end
