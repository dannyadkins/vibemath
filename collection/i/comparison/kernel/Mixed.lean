import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MixedWire

variable {I : Type*} {D p : ℤ}

/-- Restriction of a character to the subgroup inserted by multiplication
by D in a cyclic group of modulus DQ. No loss of precision. -/
theorem restriction {Q : ℤ} (hD : D ≠ 0) (e : (I → ℤ) →ₗ[ℤ] ℤ) (x : I → ℤ) :
    D * Q ∣ e (D • x) ↔ Q ∣ e x := by
  rw [map_smul, smul_eq_mul, mul_dvd_mul_iff_left hD]

/-- Write Q = p^(a+b). A column zero on the D component has
representatives D p^a z, where one row of z is a unit mod p. -/
theorem kernel (hp : Prime p) (hD : D ≠ 0) (a b : ℕ) (z : I → ℤ)
    (hz : ∃ i, ¬ p ∣ z i) (t : ℤ) :
    (∀ i, D * p^(a+b) ∣ D * p^a * z i * t) ↔ p^b ∣ t := by
  have eq (i : I) : D * p^(a+b) ∣ D * p^a * z i * t ↔ p^b ∣ z i * t := by
    rw [pow_add, ← mul_assoc D, mul_assoc (D * p^a),
      mul_dvd_mul_iff_left (mul_ne_zero hD (pow_ne_zero _ hp.ne_zero))]
  simp_rw [eq]
  obtain ⟨i, hi⟩ := hz
  exact ⟨fun h => hp.pow_dvd_of_dvd_mul_right _ hi (by rw [mul_comm]; exact h i),
         fun h j => dvd_mul_of_dvd_right h _⟩

/-- If a translated generator has off-block coefficient 2^a z
with z invertible modulo 2^s, it hits every target of depth s.
Here B contains the other prime and all unused higher digits. -/
theorem hit (B z u v t : ℤ) (a s : ℕ) (bezout : u*z + v*2^s = 1) :
    ∃ x : ℤ, B*2^(a+s) ∣ B * (2^a*z) * x - (B*2^a)*t := by
  refine ⟨u*t, -v*t, ?_⟩
  rw [pow_add]
  linear_combination B * (2:ℤ)^a * t * bezout

/-- The size contradiction is unchanged by a vanishing kernel cost.
The assumptions are the indicated order inequalities in signal units. -/
theorem cold_kills (size lost image hot : ℝ) (positive : 0 < hot)
    (total : size = hot) (kernelCold : lost ≤ 0)
    (targetCold : image ≤ 0) (grade : size ≤ lost + image) : False := by
  linarith

#print axioms restriction
#print axioms kernel
#print axioms hit
#print axioms cold_kills
end MixedWire
