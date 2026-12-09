import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace FermatDiscriminant
open Matrix
open scoped Matrix

variable {r d R : Type*} [Fintype r] [Fintype d] [DecidableEq r] [DecidableEq d]
    [CommRing R] [IsDomain R]

/-- The Gram determinant of an evaluation matrix and of its integral relations.
Columns of B complete the relation columns K. A unimodular completion has
squared determinant one, so the denominator in the covolume formula disappears. -/
theorem embedding_gram_identity
    (T : Matrix d (r ⊕ d) R) (K : Matrix (r ⊕ d) r R) (B : Matrix (r ⊕ d) d R)
    (hk : T*K=0) (hn : (Kᵀ*K).det ≠ 0) :
    (T*Tᵀ).det * (fromCols K B).det^2 = (T*B).det^2 * (Kᵀ*K).det := by
  let M := fromRows Kᵀ T
  have hit : Kᵀ*Tᵀ = 0 := by rw [← transpose_mul, hk, transpose_zero]
  have hG : M.det^2 = (Kᵀ*K).det * (T*Tᵀ).det := by
    calc M.det^2 = (M * Mᵀ).det := by rw [det_mul,det_transpose,pow_two]
         _ = _ := by simp only [M,transpose_fromRows,transpose_transpose,
                fromRows_mul_fromCols,hk,hit,det_fromBlocks_zero₂₁]
  have hU : M.det * (fromCols K B).det = (Kᵀ*K).det * (T*B).det := by
    rw [← det_mul]
    simp only [M,fromRows_mul_fromCols,hk,det_fromBlocks_zero₂₁]
  apply mul_left_cancel₀ hn
  calc
    _ = M.det^2 * (fromCols K B).det^2 := by rw [hG]; ring
    _ = ((Kᵀ*K).det * (T*B).det)^2 := by rw [←mul_pow,hU]
    _ = _ := by ring

#print axioms embedding_gram_identity
end FermatDiscriminant
