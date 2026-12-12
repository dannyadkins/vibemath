import kisin.Specialization
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
A second certificate for the centralizer argument. The coordinate blocks
are the successive diagonals of 5 times the contracted double adjoint.
-/
namespace IntegralFrobenius
section Blocks
variable {k : Type*} [Field k]

def mainDiagonal (v : k × k × k × k) : k × k × k × k :=
  (3 * v.1 - 3 * v.2.1,
   -3 * v.1 + 7 * v.2.1 - 4 * v.2.2.1,
   -4 * v.2.1 + 7 * v.2.2.1 - 3 * v.2.2.2,
   -3 * v.2.2.1 + 3 * v.2.2.2)

theorem mainDiagonalIdentity (v : k × k × k × k) :
    mainDiagonal (mainDiagonal (mainDiagonal v)) - (20 : k) • mainDiagonal (mainDiagonal v) +
      (108 : k) • mainDiagonal v - (144 : k) • v =
      ((-36) * (v.1 + v.2.1 + v.2.2.1 + v.2.2.2),
        (-36) * (v.1 + v.2.1 + v.2.2.1 + v.2.2.2),
        (-36) * (v.1 + v.2.1 + v.2.2.1 + v.2.2.2),
        (-36) * (v.1 + v.2.1 + v.2.2.1 + v.2.2.2)) := by
  ext <;> simp only [mainDiagonal, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

#print axioms mainDiagonalIdentity

def upperOne (v : k × k × k) : k × k × k :=
  (6 * v.1 - 2 * v.2.1,
   -6 * v.1 + 8 * v.2.1 - 2 * v.2.2,
   -6 * v.2.1 + 6 * v.2.2)

theorem upperOneIdentity (v : k × k × k) :
    upperOne (upperOne (upperOne v)) - (20 : k) • upperOne (upperOne v) +
      (108 : k) • upperOne v - (144 : k) • v =
      0 := by
  ext <;> simp only [upperOne, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

#print axioms upperOneIdentity

def lowerOne (v : k × k × k) : k × k × k :=
  (6 * v.1 - 6 * v.2.1,
   -2 * v.1 + 8 * v.2.1 - 6 * v.2.2,
   -2 * v.2.1 + 6 * v.2.2)

theorem lowerOneIdentity (v : k × k × k) :
    lowerOne (lowerOne (lowerOne v)) - (20 : k) • lowerOne (lowerOne v) +
      (108 : k) • lowerOne v - (144 : k) • v =
      0 := by
  ext <;> simp only [lowerOne, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

#print axioms lowerOneIdentity

def upperTwo (v : k × k) : k × k :=
  (9 * v.1 - 1 * v.2,
   -9 * v.1 + 9 * v.2)

theorem upperTwoIdentity (v : k × k) :
    upperTwo (upperTwo (upperTwo v)) - (20 : k) • upperTwo (upperTwo v) +
      (108 : k) • upperTwo v - (144 : k) • v =
      0 := by
  ext <;> simp only [upperTwo, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

#print axioms upperTwoIdentity

def lowerTwo (v : k × k) : k × k :=
  (9 * v.1 - 9 * v.2,
   -1 * v.1 + 9 * v.2)

theorem lowerTwoIdentity (v : k × k) :
    lowerTwo (lowerTwo (lowerTwo v)) - (20 : k) • lowerTwo (lowerTwo v) +
      (108 : k) • lowerTwo v - (144 : k) • v =
      0 := by
  ext <;> simp only [lowerTwo, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] <;> ring

#print axioms lowerTwoIdentity

def outerCorner (v : k) : k :=
  (12 * v)

theorem outerCornerIdentity (v : k) :
    outerCorner (outerCorner (outerCorner v)) - (20 : k) • outerCorner (outerCorner v) +
      (108 : k) • outerCorner v - (144 : k) • v =
      0 := by
  simp only [outerCorner, smul_eq_mul]; ring

#print axioms outerCornerIdentity

end Blocks

section Centralizer
variable {k A : Type*} [Field k] [Ring A] [Module k A]

open scoped BigOperators
def contracted (P : A →ₗ[k] A) (u v : Fin 16 → A) (z : A) : A :=
  (5 : k) • ∑ i, comm (P (u i)) (comm (P (v i)) z)

theorem noExtraCentralizer (P : A →ₗ[k] A) (tr : A →ₗ[k] k)
    (u v : Fin 16 → A) (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (cert : ∀ z, let T := contracted P u v
      T (T (T z)) - (20 : k) • T (T z) + (108 : k) • T z - (144 : k) • z =
      ((-36 : k) * tr z) • (1 : A))
    (z : A) (trz : tr z = 0) (central : ∀ x, comm z (P x) = 0) : z = 0 := by
  have hzero : contracted P u v 0 = 0 := by simp [contracted, comm]
  have hz : contracted P u v z = 0 := by
    have flip (x : A) : comm (P x) z = 0 := by
      unfold comm
      exact sub_eq_zero.mpr (sub_eq_zero.mp (central x)).symm
    unfold contracted
    simp only [flip]
    simp [comm]
  have h := cert z
  dsimp only at h
  rw [hz, hzero, hzero, trz] at h
  simp only [smul_zero, sub_zero, add_zero, zero_sub, mul_zero, zero_smul, neg_eq_zero] at h
  have nz : (144 : k) ≠ 0 := by
    rw [show (144 : k) = 2^4 * 3^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three)
  have cancel := congrArg (fun a : A => (144 : k)⁻¹ • a) h
  rw [← mul_smul, inv_mul_cancel₀ nz, one_smul, smul_zero] at cancel
  exact cancel

#print axioms noExtraCentralizer
end Centralizer
end IntegralFrobenius
