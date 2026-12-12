import frey_mazur.formal.Phase
import frey_mazur.formal.Riemann

set_option autoImplicit false
noncomputable section
namespace Coleman.KernelMatrix
open Phase
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (H : Kernel E)

theorem continuous [FiniteDimensional ℝ E] : Continuous (fun x => (H.B x x).re) := by
  let B (x : E) : E →ₗ[ℝ] ℂ :=
    { toFun := H.B x
      map_add' := H.add_right x
      map_smul' := fun c y => by rw [H.real_right];rfl }
  let M : E →ₗ[ℝ] E →L[ℝ] ℂ :=
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := by intro x y;ext1 z;exact H.add x y z
      map_smul' := by intro c x;ext1 y;exact H.real c x y }
  exact Complex.continuous_re.comp (M.continuous_of_finiteDimensional.clm_apply continuous_id)

def alt : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := H.alt x
      map_add' := fun u v => by simp only [Kernel.alt,H.add,Complex.add_im]
      map_smul' := fun c u => by simp [Kernel.alt,H.real] }
  map_add' := by
    intro x y
    ext1 z
    exact (show H.alt (x+y) z = H.alt x z + H.alt y z by
      simp only [Kernel.alt,H.add_right,Complex.add_im])
  map_smul' := by
    intro c x
    ext1 z
    exact (show H.alt (c • x) z = c • H.alt x z by simp [Kernel.alt,H.real_right])

#print axioms continuous
#print axioms alt

open AV Period Matrix IntegralForm
open scoped Matrix
variable {a : ℕ} (L : RealSpace a ≃ₗ[ℝ] E)
    (h : ∀ x y : Λ a, ∃ m : ℤ, H.alt (L (vec x)) (L (vec y)) = (m : ℝ))

def table (h : ∀ x y : Λ a, ∃ m : ℤ, H.alt (L (vec x)) (L (vec y)) = (m : ℝ)) : Rect a a := Matrix.of fun i j =>
  (h (Pi.single i 1) (Pi.single j 1)).choose

include h

theorem entry (i j : Fin a) :
    (table H L h i j : ℝ) =
    H.alt (L (vec (Pi.single i 1))) (L (vec (Pi.single j 1))) :=
  (h _ _).choose_spec.symm

theorem skew : (table H L h)ᵀ = -table H L h := by
  ext i j
  apply Int.cast_injective (α := ℝ)
  rw [transpose_apply,Matrix.neg_apply,Int.cast_neg,entry,entry,H.skew]

theorem eval (x y : RealSpace a) :
    Riemann.real (table H L h) x y = H.alt (L x) (L y) := by
  change _ = alt H (L x) (L y)
  rw [Riemann.expand x,Riemann.expand y]
  simp only [Riemann.real,Matrix.mulVec_sum,sum_dotProduct,Matrix.mulVec_smul,
    smul_dotProduct,dotProduct_sum,dotProduct_smul,Finset.smul_sum,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e := Riemann.real_vec (table H L h) (Pi.single j 1) (Pi.single i 1)
  simp only [form,Matrix.mulVec_single_one,single_one_dotProduct,Matrix.col_apply] at e
  rw [entry] at e
  unfold Riemann.real at e
  rw [e]
  rfl

theorem lattice (x y : Λ a) :
    ((form (table H L h) x y : ℤ) : ℝ) = H.alt (L (vec x)) (L (vec y)) := by
  rw [← Riemann.real_vec,eval]

#print axioms skew
#print axioms eval
#print axioms lattice
end Coleman.KernelMatrix
end
