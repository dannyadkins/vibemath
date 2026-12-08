module

public import UniformFermat.Bound
public import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace UniformFermat
open AbcInequalityRelative.AbcStatement NumberField Real Module IntermediateField

def logRootDisc (K : Type) [Field K] [NumberField K] :=
  log |(NumberField.discr K : ℝ)| / finrank ℚ K

/-- Silverman's relative height-discriminant theorem applied successively to
ℚ ⊆ ℚ(x) ⊆ ℚ(x,y), with the discriminant tower law. -/
def SilvermanTower : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x y : K), IntermediateField.adjoin ℚ {x,y} = ⊤ →
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a*b = finrank ℚ K ∧
      logRootDisc K ≤ 2*((a:ℝ)-1)*absoluteLogHeight x +
        2*((b:ℝ)-1)*absoluteLogHeight y + log (finrank ℚ K)

/-- The weakened Voutier height bound, including rational coordinates. -/
def Voutier : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 → ¬IsOfFinOrder x →
    1 ≤ (finrank ℚ K : ℝ) * (L (finrank ℚ K))^3 * absoluteLogHeight x

/-- Absolute and relative generator forms of Silverman's inequality in absolute Weil heights.
The displayed height of a generator may be measured in the ambient number field. -/
structure SilvermanEstimate : Prop where
  absolute (K : Type) [Field K] [NumberField K] (x : K) :
    logRootDisc ℚ⟮x⟯ ≤ 2*((finrank ℚ ℚ⟮x⟯ : ℝ)-1)*absoluteLogHeight x + log (finrank ℚ ℚ⟮x⟯)
  relative (K : Type) [Field K] [NumberField K] (M : IntermediateField ℚ K) (y : K) :
    M⟮y⟯ = ⊤ → logRootDisc K ≤ logRootDisc M + 2*((finrank M K : ℝ)-1)*absoluteLogHeight y + log (finrank M K)

theorem silverman_tower_of_estimate (s : SilvermanEstimate) : SilvermanTower := by
  intro K _ _ x y gen
  let M := ℚ⟮x⟯
  have hg : M⟮y⟯ = ⊤ := by
    apply (IntermediateField.restrictScalars_eq_top_iff (K := ℚ)).mp
    rw [show M⟮y⟯.restrictScalars ℚ = ℚ⟮x,y⟯ from IntermediateField.adjoin_simple_adjoin_simple ..]
    simpa [Set.singleton_union] using gen
  have hd := Module.finrank_mul_finrank ℚ M K
  refine ⟨finrank ℚ M, finrank M K, Module.finrank_pos, Module.finrank_pos, hd, ?_⟩
  have h1 := s.absolute K x
  have h2 := s.relative K M y hg
  change logRootDisc M ≤ 2*((finrank ℚ M:ℝ)-1)*absoluteLogHeight x + log (finrank ℚ M) at h1
  have ha : (finrank ℚ M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hb : (finrank M K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← hd, Nat.cast_mul, Real.log_mul ha hb]
  linarith

/-- Voutier, Corollary 2, together with the elementary degree-one height bound.
Here m is the degree of x itself. -/
structure VoutierEstimate : Prop where
  rationalCase (K : Type) [Field K] [NumberField K] (x : K) :
    x ≠ 0 → ¬IsOfFinOrder x → (minpoly ℚ x).natDegree = 1 → log 2 ≤ absoluteLogHeight x
  corollaryTwo (K : Type) [Field K] [NumberField K] (x : K) :
    x ≠ 0 → ¬IsOfFinOrder x → let m := (minpoly ℚ x).natDegree
    2 ≤ m → 2/(log (3*(m:ℝ)))^3 < (m:ℝ)*absoluteLogHeight x

theorem voutier_of_estimate (v : VoutierEstimate) : Voutier := by
  intro K _ _ x hx ht
  let d := finrank ℚ K
  let m := (minpoly ℚ x).natDegree
  have hd : 1 ≤ d := Module.finrank_pos
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm : 1 ≤ m := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have hmd : m ≤ d := minpoly.natDegree_le x
  have hmd' : (m:ℝ) ≤ d := by exact_mod_cast hmd
  have hH : 0 ≤ absoluteLogHeight x := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 2 ≤ L d := by unfold L; linarith [Real.log_nonneg hD]
  change 1 ≤ (d:ℝ)*(L d)^3*absoluteLogHeight x
  by_cases h1 : m = 1
  · have h := v.rationalCase K x hx ht h1
    have hh : 1/2 ≤ absoluteLogHeight x := by linarith [Real.log_two_gt_d9]
    have hl3 : (2:ℝ)^3 ≤ (L d)^3 := pow_le_pow_left₀ (by norm_num) hL _
    calc
      1 ≤ (1:ℝ)*2^3*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul hD hl3 (by norm_num) (by positivity)) hh
        (by norm_num) (by positivity)
  · have hm2 : 2 ≤ m := by omega
    have hm2' : (2:ℝ) ≤ m := by exact_mod_cast hm2
    have hpos := Real.log_pos (show (1:ℝ) < 3*m by linarith)
    have H := (div_lt_iff₀ (pow_pos hpos 3)).mp (v.corollaryTwo K x hx ht hm2)
    have hl : log (3*(m:ℝ)) ≤ L d := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      unfold L
      linarith [Real.log_three_lt_d9, Real.log_le_log (by positivity : (0:ℝ)<m) hmd']
    calc
      1 ≤ (m:ℝ)*absoluteLogHeight x*(log (3*(m:ℝ)))^3 := by linarith
      _ ≤ (d:ℝ)*absoluteLogHeight x*(L d)^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hmd' hH) (pow_le_pow_left₀ hpos.le hl 3)
          (by positivity) (by positivity)
      _ = _ := by ring

end UniformFermat
