import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! Descent of a separating equation. Rows are evaluations of a fixed
finite list of monomials. The witness that the equation is nontrivial
can itself be a point over an arbitrary extension field. -/
set_option autoImplicit false
namespace EffectiveUniformity
open Module
variable {K L I : Type*} [Field K] [Field L] [Algebra K L] [Fintype I]

theorem descendCut (rows : Set (I → K)) (x c : I → L)
    (vanish : ∀ y ∈ rows, (∑ i, y i • c i) = 0)
    (survive : (∑ i, c i * x i) ≠ 0) :
    ∃ b : I → K, (∀ y ∈ rows, (∑ i, y i * b i) = 0) ∧
      (∑ i, algebraMap K L (b i) * x i) ≠ 0 := by
  classical
  let V := Submodule.span K (Set.range c)
  let a : I → V := fun i => ⟨c i,Submodule.subset_span (Set.mem_range_self _)⟩
  have : FiniteDimensional K V :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  let B := Module.finBasis K V
  let coord := fun j i => B.repr (a i) j
  have v j (y : I → K) (hy : y ∈ rows) : (∑ i, y i * coord j i) = 0 := by
    have h : (∑ i, y i • a i) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum,a] using vanish y hy
    have r := congrArg (B.coord j) h
    simpa [map_sum, coord, Module.Basis.coord_apply] using r
  by_contra! bad
  apply survive
  calc
    _ = ∑ i, (∑ j, algebraMap K L (coord j i) * (B j).val) * x i := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg V.subtype (B.sum_repr (a i))
      rw [map_sum] at h
      have he : (∑ j, algebraMap K L (coord j i) * (B j).val) = c i := by
        simpa only [map_smul,Submodule.subtype_apply,Algebra.smul_def] using h
      rw [he]
    _ = ∑ j, (∑ i, algebraMap K L (coord j i) * x i) * (B j).val := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        mul_right_comm _ _ _
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [bad (coord j) (v j), zero_mul]

#print axioms descendCut
end EffectiveUniformity
