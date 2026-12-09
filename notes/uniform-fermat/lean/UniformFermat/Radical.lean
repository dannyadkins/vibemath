module

public import UniformFermat.Input
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace UniformFermat
open NumberField IsDedekindDomain Real Function Height
open AbcInequalityRelative.AbcStatement
variable {K : Type} [Field K] [NumberField K]
abbrev PrimeOf (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

private def weight (x : K) (w : FinitePlace K) := log⁺ (w x)
private def mass (x : K) (w : FinitePlace K) := weight x w + weight x⁻¹ w

private theorem finite_weight {x : K} (hx : x ≠ 0) : HasFiniteSupport (weight x) := by
  apply (FinitePlace.hasFiniteMulSupport hx).subset
  intro w hw
  change w x ≠ 1
  intro h
  apply hw
  simp [weight, h]

private theorem finite_mass {x : K} (hx : x ≠ 0) : HasFiniteSupport (mass x) :=
  Function.HasFiniteSupport.add (finite_weight hx) (finite_weight (inv_ne_zero hx))

private theorem sum_weight (x : K) : ∑ᶠ w, weight x w ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private theorem sum_mass {x : K} (hx : x ≠ 0) : ∑ᶠ w, mass x w ≤ 2*logHeight₁ x := by
  unfold mass
  rw [finsum_add_distrib (finite_weight hx) (finite_weight (inv_ne_zero hx))]
  linarith [sum_weight x, sum_weight x⁻¹, Height.logHeight₁_inv x]

private theorem local_norm_le {x : K} (hx : x ≠ 0) (v : PrimeOf K)
    (hv : v.valuation K x ≠ 1) :
    log (v.asIdeal.absNorm : ℝ) ≤ mass x (FinitePlace.mk v) := by
  let m := WithZero.log (v.valuation K x)
  have hxv := (v.valuation K).ne_zero_iff.mpr hx
  have hm : m ≠ 0 := by
    intro h
    apply hv
    rw [← WithZero.exp_log hxv]
    change WithZero.exp m = 1
    simp [h]
  have hnorm : 1 ≤ (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hlog := Real.log_nonneg hnorm
  have hval : Real.log (FinitePlace.mk v x) = (m : ℝ)*log (v.asIdeal.absNorm : ℝ) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hxv]
    push_cast
    rw [Real.log_zpow]
  unfold mass weight
  rw [map_inv₀, Real.posLog_apply, Real.posLog_apply, Real.log_inv, hval]
  rcases lt_or_gt_of_ne hm with neg | pos
  · have hn : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn hlog, le_max_left (0:ℝ) ((m:ℝ)*log v.asIdeal.absNorm),
      le_max_right (0:ℝ) (-((m:ℝ)*log v.asIdeal.absNorm))]
  · have hn : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    linarith [mul_le_mul_of_nonneg_right hn hlog, le_max_right (0:ℝ) ((m:ℝ)*log v.asIdeal.absNorm),
      le_max_left (0:ℝ) (-((m:ℝ)*log v.asIdeal.absNorm))]

/-- A unit first coordinate forces the second to have no pole. At all
other primes the two finite weights of the first coordinate already
cover the support. -/
theorem radical_three_heights {x y : K} {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (eqn : x^p + y^p = 1) :
    logarithmicRadical (x^p) ≤ 2*absoluteLogHeight x + absoluteLogHeight y := by
  classical
  have hp : p ≠ 0 := by rintro rfl; norm_num at eqn
  let f := fun v : PrimeOf K => if v.valuation K (x^p) ≠ 1 ∨ v.valuation K (x^p-1) ≠ 1
    then log (v.asIdeal.absNorm : ℝ) else 0
  let e := @FinitePlace.equivHeightOneSpectrum K _ _
  have he : ∀ w : FinitePlace K, FinitePlace.mk (e w) = w := FinitePlace.mk_maximalIdeal
  have upper (w : FinitePlace K) : f (e w) ≤ mass x w + weight y⁻¹ w := by
    have mx : 0 ≤ mass x w := add_nonneg posLog_nonneg posLog_nonneg
    have my : 0 ≤ weight y⁻¹ w := posLog_nonneg
    dsimp only [f]
    split_ifs with hv
    · by_cases hu : (e w).valuation K x = 1
      · have ey : y^p = 1-x^p := by linear_combination eqn
        have ey' : x^p-1 = -(y^p) := by linear_combination eqn
        have ny : (e w).valuation K y ≠ 1 := by
          intro hyu
          simp [ey', map_pow, hu, hyu] at hv
        have bound : (e w).valuation K y ^ p ≤ 1 := by
          rw [← map_pow, ey]
          apply Valuation.map_sub_le <;> simp [hu]
        have vy : (e w).valuation K y ≤ 1 :=
          le_of_not_gt (fun gt => (not_lt_of_ge bound) (one_lt_pow₀ gt hp))
        have wy : w y ≤ 1 := by
          rw [← he w, FinitePlace.mk_apply, FinitePlace.norm_embedding']
          exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff
            (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (e w))).mpr vy
        have zero : weight y w = 0 := (Real.posLog_eq_zero_iff _).mpr (by
          rwa [abs_of_nonneg (apply_nonneg w y)])
        have hh := local_norm_le hy (e w) ny
        rw [he, mass, zero, zero_add] at hh
        linarith
      · have hh := local_norm_le hx (e w) hu
        rw [he] at hh
        linarith
    · positivity
  have sumBound : ∑ᶠ v, f v ≤ (∑ᶠ w, mass x w) + ∑ᶠ w, weight y⁻¹ w := by
    rw [← finsum_comp_equiv e, ← finsum_add_distrib (finite_mass hx) (finite_weight (inv_ne_zero hy))]
    by_cases hf : HasFiniteSupport (fun w => f (e w))
    · exact finsum_le_finsum hf (Function.HasFiniteSupport.add
        (finite_mass hx) (finite_weight (inv_ne_zero hy))) upper
    · rw [finsum_of_not_hasFiniteSupport hf]
      exact finsum_nonneg fun _ => add_nonneg (add_nonneg posLog_nonneg posLog_nonneg) posLog_nonneg
  have bound : ∑ᶠ v, f v ≤ 2*logHeight₁ x + logHeight₁ y := by
    linarith [sum_mass hx, sum_weight y⁻¹, Height.logHeight₁_inv y]
  unfold logarithmicRadical absoluteLogHeight
  simp only [finsum_eq_if]
  change (∑ᶠ v, f v) / _ ≤ _
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right bound (Nat.cast_nonneg _)

/-- The logarithmic radical of the powered point is paid for by the two unpowered heights. -/
theorem radical_le {x y : K} {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (eqn : x^p + y^p = 1) :
    logarithmicRadical (x^p) ≤ 2*(absoluteLogHeight x + absoluteLogHeight y) := by
  have hy' : 0 ≤ absoluteLogHeight y := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [radical_three_heights hx hy eqn]

end UniformFermat
