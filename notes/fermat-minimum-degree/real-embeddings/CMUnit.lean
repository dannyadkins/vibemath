import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace FermatCMUnit
open NumberField
open scoped ComplexConjugate

private theorem square_gap {a b : ℝ} {n : ℕ} (hn : 2 < n)
    (ha : 0 < a) (hb : 0 < b) (h : a ^ n ≤ 1 + b ^ n) :
    a ^ 2 - b ^ 2 < 1 := by
  by_contra! hgap
  have hab : b < a := by nlinarith
  have ha1 : 1 < a := by nlinarith [sq_pos_of_pos hb]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have hk0 : k ≠ 0 := by omega
  have hka := one_lt_pow₀ ha1 hk0
  have hkb := pow_le_pow_left₀ hb.le hab.le k
  rw [hk, pow_add, pow_add] at h
  nlinarith [mul_le_mul_of_nonneg_right hgap (le_of_lt (pow_pos ha k)),
    mul_le_mul_of_nonneg_left hkb (sq_nonneg b)]

private theorem norm_power_sub {a b : ℂ} {n : ℕ} (h : a ^ n + b ^ n = 1) :
    ‖a‖ ^ n ≤ 1 + ‖b‖ ^ n := by
  have h' : a ^ n = 1 - b ^ n := eq_sub_of_add_eq h
  calc
    ‖a‖ ^ n = ‖a ^ n‖ := (norm_pow _ _).symm
    _ = ‖1 - b ^ n‖ := congrArg norm h'
    _ ≤ ‖(1 : ℂ)‖ + ‖b ^ n‖ := norm_sub_le _ _
    _ = 1 + ‖b‖ ^ n := by rw [norm_one, norm_pow]

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

private noncomputable def normProduct (x : K) : K := x * IsCMField.complexConj K x

private theorem integral_product {x : K} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (normProduct x) :=
  hx.mul (hx.map (IsCMField.complexConj K))

private theorem embedding_product (σ : K →+* ℂ) (x : K) :
    σ (normProduct x) = ((‖σ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [normProduct, map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj']
  push_cast
  rfl

omit [IsCMField K] in
private theorem integral_zero {x : K} (hi : IsIntegral ℤ x)
    (h : ∀ σ : K →+* ℂ, ‖σ x‖ < 1) : x = 0 := by
  by_contra hn
  have hn' : (⟨x, hi⟩ : 𝓞 K) ≠ 0 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn'
  exact (h σ).not_ge hσ

/-- In a CM field the two integral nonzero Fermat coordinates have identical
products with their complex conjugates. -/
theorem norm_products_equal {x y : K} {n : ℕ} (hn : 2 < n)
    (hx : x ≠ 0) (hy : y ≠ 0) (ix : IsIntegral ℤ x) (iy : IsIntegral ℤ y)
    (h : x ^ n + y ^ n = 1) :
    x * IsCMField.complexConj K x = y * IsCMField.complexConj K y := by
  apply sub_eq_zero.mp
  apply integral_zero ((integral_product ix).sub (integral_product iy))
  intro σ
  have hx' : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
  have hy' : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy)
  have eqn : (σ x)^n + (σ y)^n = 1 := by simpa using congrArg σ h
  rw [map_sub, embedding_product, embedding_product, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [square_gap hn hy' hx' (norm_power_sub ((add_comm _ _).trans eqn))],
    square_gap hn hx' hy' (norm_power_sub eqn)⟩

/-- One unit coordinate in an affine Fermat solution suffices for both coordinates
to be roots of unity at every exponent greater than two. -/
theorem torsion_of_unit_coordinate {x y : K} {n : ℕ} (hn : 2 < n)
    (hx : x ≠ 0) (hy : y ≠ 0) (ix : IsIntegral ℤ x) (ix' : IsIntegral ℤ x⁻¹)
    (h : x ^ n + y ^ n = 1) :
    (∃ (m : ℕ) (_ : 0 < m), x ^ m = 1) ∧ (∃ (m : ℕ) (_ : 0 < m), y ^ m = 1) := by
  have iy : IsIntegral ℤ y := by
    apply IsIntegral.of_pow (n := n) (by omega)
    rw [show y ^ n = 1 - x ^ n from eq_sub_of_add_eq ((add_comm _ _).trans h)]
    exact isIntegral_one.sub (ix.pow n)
  have he : normProduct x = normProduct y := norm_products_equal hn hx hy ix iy h
  have hnorm (σ : K →+* ℂ) : ‖σ x‖ = ‖σ y‖ := by
    have z := congrArg σ he
    rw [embedding_product, embedding_product, Complex.ofReal_inj] at z
    nlinarith [norm_nonneg (σ x), norm_nonneg (σ y)]
  have hi : normProduct x⁻¹ = 1 := by
    apply sub_eq_zero.mp
    apply integral_zero ((integral_product ix').sub isIntegral_one)
    intro σ
    have ha : 0 < ‖σ x‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hx)
    have eqn : (σ x)^n + (σ y)^n = 1 := by simpa using congrArg σ h
    have tri := norm_add_le ((σ x)^n) ((σ y)^n)
    rw [eqn, norm_one, norm_pow, norm_pow, ← hnorm σ] at tri
    have reciprocal : (‖σ x‖⁻¹)^n ≤ 2 := by
      rw [inv_pow, inv_eq_one_div, div_le_iff₀ (pow_pos ha n)]
      linarith
    have upper : (‖σ x‖⁻¹)^2 < 2 := by
      by_contra! hge
      have hb : 1 < ‖σ x‖⁻¹ := by nlinarith [inv_pos.mpr ha]
      exact (not_lt_of_ge reciprocal) (hge.trans_lt (pow_lt_pow_right₀ hb hn))
    rw [map_sub, map_one, embedding_product, map_inv₀, norm_inv,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by nlinarith [sq_pos_of_pos (inv_pos.mpr ha)], by linarith⟩
  have ones (σ : K →+* ℂ) : ‖σ x‖ = 1 := by
    have z := congrArg σ hi
    rw [embedding_product, map_one, map_inv₀, norm_inv, inv_pow,
      ← Complex.ofReal_one, Complex.ofReal_inj, inv_eq_one] at z
    nlinarith [norm_nonneg (σ x)]
  exact ⟨Embeddings.pow_eq_one_of_norm_eq_one K ℂ ix ones,
    Embeddings.pow_eq_one_of_norm_eq_one K ℂ iy (fun σ => (hnorm σ).symm.trans (ones σ))⟩

end FermatCMUnit

#print axioms FermatCMUnit.norm_products_equal
#print axioms FermatCMUnit.torsion_of_unit_coordinate
