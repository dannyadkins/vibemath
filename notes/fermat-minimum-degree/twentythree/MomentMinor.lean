import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

namespace FermatMoments

open IsLocalRing Matrix

variable {R n : Type*} [CommRing R] [IsLocalRing R] [Fintype n] [DecidableEq n]

/-- On any square minor invertible in the residue field, an error one digit
deeper does not affect the recovered leading digit of the coefficients. -/
theorem recover_on_minor (B : Matrix n n R) (hB : residue R B.det ≠ 0)
    (p : R) (h : ℕ) (x err b : n → R)
    (hx : B.mulVec x + p^(h+1) • err = p^h • b) :
    x = p^h • (B⁻¹.mulVec b - p • B⁻¹.mulVec err) := by
  have key := congrArg (fun y => B⁻¹.mulVec y) hx
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B ((residue_ne_zero_iff_isUnit _).mp hB), Matrix.one_mulVec] at key
  rw [smul_sub, smul_smul, ← pow_succ]
  exact eq_sub_of_add_eq key

end FermatMoments

#print axioms FermatMoments.recover_on_minor
