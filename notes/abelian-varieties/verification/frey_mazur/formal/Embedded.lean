import frey_mazur.formal.Rational
import frey_mazur.formal.Absolute
import frey_mazur.formal.Inherited

set_option autoImplicit false
noncomputable section
namespace Coleman.Embedded
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj AV Rational
variable {K : Type} [Field K] [IsAlgClosed K] {A : AV K}
    {X : Over (Spec (.of K))}

theorem multiplication (Z : Closeds A.G.X.left) (q : X ⟶ A.G.X)
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (s : ∀ a b : Pt X, loc ((a ≫ q) * (b ≫ q)) ∈ Z) :
    ∃ m : X ⊗ X ⟶ carrier A.G.X Z, m ≫ inclusion A.G.X Z = (q ⊗ₘ q) ≫ μ := by
  have : IsProper (X ⊗ X).hom := by
    change IsProper (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have : GeometricallyIntegral (X ⊗ X).hom := by
    change GeometricallyIntegral (pullback.fst X.hom X.hom ≫ X.hom)
    apply integral_comp
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ⊗ X).hom
  apply Rational.factor
  intro t
  have e : t = lift (t ≫ fst _ _) (t ≫ snd _ _) := by rw [← comp_lift,lift_fst_snd,Category.comp_id]
  rw [e,← Category.assoc,lift_map]
  exact s _ _

theorem build (Z : Closeds A.G.X.left) (irr : IsIrreducible (Z : Set A.G.X.left))
    (unit : loc η[A.G.X] ∈ Z)
    (neg : ∀ a : Pt A.G.X, loc a ∈ Z → loc (a ≫ ι) ∈ Z)
    (add : ∀ a b : Pt A.G.X, loc a ∈ Z → loc b ∈ Z → loc (a*b) ∈ Z) :
    ∃ (Y : AV K) (j : Y.Hom A), topologicalKrullDim (ClosedSet.locus Z) = (Y.dim : WithBot ℕ∞) ∧
      Function.Injective (pts j) ∧ ∀ a : Pt A.G.X, loc a ∈ Z →
        ∃ b : Pt Y.G.X, b ≫ (raw j).hom.hom = a := by
  let T := carrier A.G.X Z
  let q : T ⟶ A.G.X := inclusion A.G.X Z
  have : IsIntegral T.left := ClosedSet.integral Z irr
  have : IsProper T.hom := Rational.proper Z
  have := Absolute.geometric T.hom
  have : Mono q.left := inferInstanceAs (Mono (ClosedSet.inc Z))
  have : Mono q := Over.mono_of_mono_left q
  obtain ⟨e,he⟩ := (Rational.point Z η[A.G.X]).mp unit
  obtain ⟨i,hi⟩ := Rational.factor Z (q ≫ ι) (by
    intro y
    rw [← Category.assoc]
    exact neg _ (contains Z y))
  obtain ⟨m,hm⟩ := multiplication Z q (fun x y => add _ _ (contains Z x) (contains Z y))
  let _ : GrpObj T := Inherited.law q m i e hm hi he
  have : IsMonHom q := ⟨he,hm⟩
  let Y : AV K := ⟨Grp.mk T,inferInstance,inferInstance⟩
  let j : Y.Hom A := Additive.ofMul (Grp.homMk q)
  refine ⟨Y,j,AV.dim_spec Y,fun a b eq => ?_,fun a ha => (Rational.point Z a).mp ha⟩
  exact Additive.toMul.injective ((cancel_mono q).mp (congrArg Additive.toMul eq))

#print axioms multiplication
#print axioms build

end Coleman.Embedded
end
