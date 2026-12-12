import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Core algebra for the integral Frobenius obstruction in surfaces.tex.
Works in any associative algebra. All assumptions are explicit.
-/
namespace IntegralFrobenius

theorem nonnegative {p e m : ℤ} (ram : 2*e < p-1)
    (nonneg : 0 ≤ e) (frob : m - 2*e ≤ p*m) : 0 ≤ m := by
  by_contra h
  have h₁ : m ≤ -1 := by omega
  have h₂ : 0 ≤ p-1 := by omega
  nlinarith [mul_le_mul_of_nonneg_left h₁ h₂]

theorem negativeWeightVanishes {e w v : ℤ} (he : 0 < e)
    (hw : w < 0) (lattice : 0 ≤ v + e*w) : 0 < v := by
  have := mul_neg_of_pos_of_neg he hw
  omega

variable {k A : Type*} [Field k] [Ring A] [Module k A]

def comm (x y : A) : A := x*y - y*x

theorem centralDifference (P : A →ₗ[k] A) (D : A)
    (idem : ∀ x, P (P x) = P x)
    (invariant : ∀ x y, P (comm (P x) y) = comm (P x) (P y))
    (grade : ∀ x, P (comm D x) = comm D (P x)) (x : A) :
    comm (D - P D) (P x) = 0 := by
  have hg := grade (P x)
  rw [idem] at hg
  have hi := invariant x D
  have neg : comm D (P x) = -comm (P x) D := by unfold comm; noncomm_ring
  rw [neg, map_neg, hi] at hg
  calc
    _ = -comm (P x) D - -comm (P x) (P D) := by unfold comm; noncomm_ring
    _ = 0 := sub_eq_zero.mpr hg.symm

theorem forcedInvolution (P : A →ₗ[k] A) (tr : A →ₗ[k] k) (D : A)
    (trOne : tr 1 = 4) (trD : tr D = 2)
    (trZero : ∀ x, tr (P x) = 0)
    (idem : ∀ x, P (P x) = P x)
    (invariant : ∀ x y, P (comm (P x) y) = comm (P x) (P y))
    (grade : ∀ x, P (comm D x) = comm D (P x))
    (central : ∀ z, tr z = 0 → (∀ x, comm z (P x) = 0) → z = 0) :
    P (D + D) = D + D - 1 := by
  have h : D - P D + (D - P D) - 1 = 0 := by
    apply central
    · rw [map_sub, map_add, map_sub, trZero, trD, trOne]
      ring
    · intro x
      have h₁ := centralDifference P D idem invariant grade x
      have h₂ : ∀ z w : A, comm (z + z - 1) w = comm z w + comm z w := by
        intros; unfold comm; noncomm_ring
      rw [h₂, h₁, add_zero]
  rw [map_add]
  apply sub_eq_zero.mp
  calc
    _ = -(D - P D + (D - P D) - 1) := by noncomm_ring
    _ = 0 := by rw [h, neg_zero]

theorem excludeSymmetricCube (P : A →ₗ[k] A) (tr : A →ₗ[k] k) (D : A)
    (odd : (2 : k) ≠ 0) (square : D*D = D)
    (trOne : tr 1 = 4) (trD : tr D = 2)
    (trZero : ∀ x, tr (P x) = 0)
    (idem : ∀ x, P (P x) = P x)
    (invariant : ∀ x y, P (comm (P x) y) = comm (P x) (P y))
    (grade : ∀ x, P (comm D x) = comm D (P x))
    (central : ∀ z, tr z = 0 → (∀ x, comm z (P x) = 0) → z = 0)
    (quartic : ∀ x, 100 * tr ((P x)^4) = 41 * (tr ((P x)^2))^2) :
    False := by
  have h := forcedInvolution P tr D trOne trD trZero idem invariant grade central
  have h₂ : (P (D+D))^2 = 1 := by
    rw [h, pow_two, sub_mul, mul_sub, add_mul, mul_add, square]
    simp only [one_mul, mul_one]
    noncomm_ring
  have h₄ : (P (D+D))^4 = 1 := by
    rw [show 4 = 2 + 2 from rfl, pow_add, h₂, one_mul]
  have bad := quartic (D+D)
  rw [h₄, h₂, trOne] at bad
  apply (pow_ne_zero 8 odd)
  calc
    (2 : k)^8 = 41 * 4^2 - 100 * 4 := by ring
    _ = 0 := sub_eq_zero.mpr bad.symm

#print axioms nonnegative
#print axioms negativeWeightVanishes
#print axioms centralDifference
#print axioms forcedInvolution
#print axioms excludeSymmetricCube
end IntegralFrobenius
