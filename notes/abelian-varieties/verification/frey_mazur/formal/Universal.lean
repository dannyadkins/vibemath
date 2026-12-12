import frey_mazur.formal.Translation
import frey_mazur.formal.Differentiation

set_option autoImplicit false
noncomputable section
namespace Coleman.Universal
open AlgebraicGeometry CategoryTheory AV AV.ExtensionPoints AV.Power Model Period
  Holomorphic Differentiation Translation Topology Filter
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K}

def cover (A : AV K) : V A →+ Values A ℂ :=
  (Cross.T A).exp.comp (L A).symm.toLinearEquiv.toAddEquiv.toAddMonoidHom

theorem covering (A : AV K) : IsCoveringMap (cover A) := by
  exact (Cross.cover A).comp_homeomorph (L A).symm.toHomeomorph

theorem onto (A : AV K) : Function.Surjective (cover A) :=
  (Cross.T A).onto.comp (L A).symm.surjective

theorem evaluate (A : AV K) (x) : cover A (L A x) = (Cross.T A).exp x := by
  change (Cross.T A).exp ((L A).symm (L A x)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

def eta (A : AV K) := coords A ∘ cover A

theorem origin (A : AV K) : eta A 0 = 0 := by rw [eta,Function.comp_apply,map_zero,coords_zero]

theorem deriv (A : AV K) :
    HasFDerivAt (eta A) (ContinuousLinearMap.id ℂ (V A)) 0 := by
  have h := HasFDerivAt.comp (f := (L A).symm) (g := chart A) 0
    (show HasFDerivAt (chart A) (L A).toContinuousLinearMap ((L A).symm 0) from by
      rw [map_zero]; exact derivative A) (L A).symm.hasFDerivAt
  refine hasFDerivAt_of_restrictScalars ℝ h ?_
  apply ContinuousLinearMap.ext
  intro x
  exact ((L A).apply_symm_apply x).symm

theorem agrees (A : AV K) : ∀ᶠ z in 𝓝 (0 : V A), param A (eta A z) = cover A z := by
  have h : Tendsto (cover A) (𝓝 0) (𝓝 0) := by
    simpa using (covering A).continuous.tendsto 0
  exact h.eventually (recover A)

#print axioms covering
#print axioms deriv
#print axioms agrees

theorem coordinate {R : CommRingCat.{0}} (v : Spec R ⟶ A.geometric.G.X.left) [IsOpenImmersion v]
    (r : R) (b : Values A ℂ → ℂ) (h : Reads v r b)
    (x : V A) (w : Strong.Points ℂ (Spec R)) (hw : w ≫ v = Points.forget A ℂ (cover A x)) :
    DifferentiableAt ℂ (b ∘ cover A) x := by
  have k : ContDiffAt ℂ 2 (fun z => b (cover A x + param A z)) 0 := by
    apply Translation.test v r b h (translate (cover A x) (atlas A).input) w
    change w ≫ v = Points.forget A ℂ (cover A x + param A 0)
    rw [Holomorphic.zero,add_zero,hw]
  have l := k.differentiableAt (by norm_num)
  have m : DifferentiableAt ℂ (fun z => b (cover A x + param A z)) (eta A 0) := by
    rw [origin]; exact l
  have a : DifferentiableAt ℂ (fun z => (b ∘ cover A) (x + z)) 0 := by
    refine (m.comp 0 (deriv A).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [agrees A] with z hz
    simp only [Function.comp_apply,hz,map_add]
  simpa only [add_zero] using (differentiableAt_comp_add_left x).mp a

#print axioms coordinate
end Coleman.Universal
end
