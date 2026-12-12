import frey_mazur.formal.Holomorphic
import frey_mazur.formal.Velocity

set_option autoImplicit false
noncomputable section
namespace Coleman.Differentiation
open AV AV.Change AV.ExtensionPoints Model Period Holomorphic Topology Filter
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Points.top Points.compact Points.group
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K}

def chart (A : AV K) (x : RealSpace (d A)) : V A := coords A ((Cross.T A).exp x)

theorem velocity (A : AV K) : ∃ L : RealSpace (d A) ≃L[ℝ] V A,
    HasFDerivAt (chart A) L.toContinuousLinearMap 0 := by
  let _ : PreconnectedSpace (Values A ℂ) := Smooth.conn (Uniformization.manifold A)
  obtain ⟨D,h⟩ := Velocity.normalized (atlas A).toGerm.chart (Cross.cover A)
  exact ⟨D.trans (Origin.complexSpace A.dim),
    (Origin.complexSpace A.dim).hasFDerivAt.comp 0 h⟩

def L (A : AV K) := (velocity A).choose
theorem derivative (A : AV K) : HasFDerivAt (chart A) (L A).toContinuousLinearMap 0 :=
  (velocity A).choose_spec

theorem chart_zero (A : AV K) : chart A 0 = 0 := by rw [chart,map_zero,coords_zero]

theorem localMap_eq (f : A.geometric.Hom B.geometric) :
    (localMap f ∘ chart A) =ᶠ[𝓝 0] (chart B ∘ Cross.action f) := by
  have h : Tendsto (Cross.T A).exp (𝓝 0) (𝓝 0) := by
    simpa using (Cross.cover A).continuous.tendsto 0
  filter_upwards [h.eventually (recover A)] with x hx
  simp only [Function.comp_apply,localMap,chart,hx,Cross.commutes]

theorem conjugate (f : A.geometric.Hom B.geometric) (x : RealSpace (d A)) :
    L B (Cross.action f x) = fderiv ℂ (localMap f) 0 (L A x) := by
  let F := (Cross.action f).toContinuousLinearMap
  have hf := ((holomorphic f).differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ
  have a := HasFDerivAt.comp (f := F) (g := chart B) 0
    (show HasFDerivAt (chart B) (L B).toContinuousLinearMap (F 0) from by
      rw [map_zero]; exact derivative B) F.hasFDerivAt
  have b := HasFDerivAt.comp (f := chart A) (g := localMap f) 0
    (show HasFDerivAt (localMap f) ((fderiv ℂ (localMap f) 0).restrictScalars ℝ) (chart A 0) from by
      rw [chart_zero]; exact hf) (derivative A)
  have e := a.unique (b.congr_of_eventuallyEq (localMap_eq f).symm)
  exact DFunLike.congr_fun e x

#print axioms velocity
#print axioms localMap_eq
#print axioms conjugate

/-- Multiplication by i in the tangent space, transported back to the
normalized period coordinates. -/
def J (A : AV K) : Module.End ℝ (RealSpace (d A)) where
  toFun x := (L A).symm (Complex.I • L A x)
  map_add' x y := by rw [map_add,smul_add,map_add]
  map_smul' c x := by rw [map_smul (L A) c,smul_comm Complex.I c,map_smul (L A).symm c]; rfl

theorem apply_J (A : AV K) (x) : L A (J A x) = Complex.I • L A x :=
  (L A).apply_symm_apply _

theorem square (A : AV K) (x) : J A (J A x) = -x := by
  apply (L A).injective
  rw [apply_J,apply_J,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

theorem intertwine (f : A.geometric.Hom B.geometric) (x) :
    Cross.action f (J A x) = J B (Cross.action f x) := by
  apply (L B).injective
  rw [conjugate,apply_J,apply_J,conjugate,map_smul]

#print axioms square
#print axioms intertwine
end Coleman.Differentiation
end
