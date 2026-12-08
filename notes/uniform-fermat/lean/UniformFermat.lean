module

public import UniformFermat.HeightInputs
public import UniformFermat.Radical
public import UniformFermat.Witness
public import UniformFermat.Torsion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform minimum degree on Fermat curves. The two classical height inputs are
explicit propositions below. The supplied abc statement is used at t = 0. -/
@[expose] public section
noncomputable section
namespace UniformFermat
open AbcInequalityRelative AbcInequalityRelative.AbcStatement NumberField Real Module

theorem discr_le_of_tower (S : SilvermanTower) {K : Type} [Field K] [NumberField K]
    (x y : K) (gen : IntermediateField.adjoin ℚ {x,y} = ⊤) :
    logRootDisc K ≤ 2*((finrank ℚ K:ℝ)-1)*max (absoluteLogHeight x) (absoluteLogHeight y) +
      log (finrank ℚ K) := by
  obtain ⟨a,b,ha,hb,hab,ineq⟩ := S K x y gen
  let H := max (absoluteLogHeight x) (absoluteLogHeight y)
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have hdim : (a:ℝ)*b = finrank ℚ K := by exact_mod_cast hab
  have hx : absoluteLogHeight x ≤ H := le_max_left ..
  have hy : absoluteLogHeight y ≤ H := le_max_right ..
  have hH : 0 ≤ H := le_trans (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) hx
  have hsum : (a:ℝ)-1 + ((b:ℝ)-1) ≤ (finrank ℚ K:ℝ)-1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*((a:ℝ)-1) by linarith),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*((b:ℝ)-1) by linarith),
    mul_le_mul_of_nonneg_right hsum hH]

private theorem powered_of_estimate (k e : ℕ)
    (A : AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt 3 3 k e)
    {K : Type} [Field K] [NumberField K] {x y : K} {p : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (eqn : x^p+y^p=1) :
    (p:ℝ)*absoluteLogHeight x ≤ 3*(4*max (absoluteLogHeight x) (absoluteLogHeight y)) +
      3*logRootDisc K + (k:ℝ)*(1+log (finrank ℚ K))^e := by
  have h1 : x^p ≠ 1 := fun h => (pow_ne_zero p hy) (by simpa [h] using eqn)
  have habc := A K (x^p) (pow_ne_zero _ hx) h1
  change absoluteLogHeight (x^p) ≤ 3*logarithmicRadical (x^p) + 3*logRootDisc K +
    (k:ℝ)*(1+log (finrank ℚ K))^e at habc
  have hpow : absoluteLogHeight (x^p) = (p:ℝ)*absoluteLogHeight x := by
    simp only [absoluteLogHeight, Height.logHeight₁_pow, mul_div_assoc]
  rw [hpow] at habc
  have hr := radical_le hx hy eqn
  linarith [le_max_left (absoluteLogHeight x) (absoluteLogHeight y),
    le_max_right (absoluteLogHeight x) (absoluteLogHeight y)]

private theorem slopeTwoFamily (h : AbcInequalityRelative.Statement) :
    AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeTwoWith slopeTwoConstant E := h.2.1

private def slopeZero : ℝ := 2+1/(((0:ℕ):ℝ)+1)

private theorem zero_parameters (h : AbcInequalityRelative.Statement) :
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt slopeZero slopeZero (slopeTwoConstant 0) E :=
  slopeTwoFamily h 0

private theorem substitute_slope (x : ℝ) (k e : ℕ) (hx : x=3)
    (h : AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt x x k e) :
    AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt 3 3 k e := hx ▸ h

private theorem powered_abc (A : AbcInequalityRelative.Statement)
    {K : Type} [Field K] [NumberField K] {x y : K} {p : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (eqn : x^p+y^p=1) :
    (p:ℝ)*absoluteLogHeight x ≤ 3*(4*max (absoluteLogHeight x) (absoluteLogHeight y)) +
      3*logRootDisc K + (C:ℝ)*(1+log (finrank ℚ K))^E := by
  have hs : slopeZero = 3 := by norm_num [slopeZero]
  exact powered_of_estimate C E (substitute_slope slopeZero C E hs (zero_parameters A)) hx hy eqn

theorem bound_of_occurs (A : AbcInequalityRelative.Statement) (S : SilvermanTower) (V : Voutier)
    {p d : ℕ} (occ : Occurs p d) : (p:ℝ) ≤ ((C:ℝ)+15)*d*(L d)^(E+3) := by
  obtain ⟨K, fieldK, nfK, x, y, rfl, hx, hy, eqn, ht, gen⟩ := occ
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  let H := max (absoluteLogHeight x) (absoluteLogHeight y)
  have hsmall : 1 ≤ (finrank ℚ K:ℝ)*(L (finrank ℚ K))^3*H := by
    have hn := one_le_L hd
    rcases ht with ht | ht
    · exact (V K x hx ht).trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
    · exact (V K y hy ht).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity))
  have hH : 0 < H := by
    by_contra! h
    have hn := one_le_L hd
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (finrank ℚ K:ℝ)*(L (finrank ℚ K))^3) h
    linarith
  apply numerical (R := 4*H) hd hH le_rfl (discr_le_of_tower S x y gen) hsmall
  rcases le_total (absoluteLogHeight y) (absoluteLogHeight x) with h | h
  · simpa only [H, max_eq_left h] using powered_abc A hx hy eqn
  · have he : y^p+x^p=1 := by rwa [add_comm]
    simpa only [H, max_eq_right h, max_eq_left h] using powered_abc A hy hx he

/-- The same cutoff applies to a solution in any ambient number field. -/
theorem uniform_cutoff (A : AbcInequalityRelative.Statement) (S : SilvermanTower) (V : Voutier)
    {K : Type} [Field K] [NumberField K] {x y : K} {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (eqn : x^p+y^p=1) (ht : ¬IsOfFinOrder x ∨ ¬IsOfFinOrder y) :
    (p:ℝ) ≤ ((C:ℝ)+15)*(finrank ℚ K)*(L (finrank ℚ K))^(E+3) := by
  obtain ⟨d,hd,h⟩ := occurs_in_subfield hx hy eqn ht
  have hpos : 1 ≤ d := by
    obtain ⟨F, fF, nF, a,b,rfl,_⟩ := h
    exact Module.finrank_pos
  have hl := one_le_L hpos
  apply (bound_of_occurs A S V h).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity))
    (pow_le_pow_left₀ (by linarith) (L_mono hpos hd) _) (by positivity) (by positivity)

/-- Both inequalities for the actual minimum over generated number fields. -/
theorem minimum_degree (A : AbcInequalityRelative.Statement) (S : SilvermanTower) (V : Voutier)
    (p : ℕ) (hp : p.Prime) :
    (p:ℝ) / (((C:ℝ)+15)*(L p)^(E+3)) ≤ minDegree p hp ∧ minDegree p hp ≤ p := by
  have h := minDegree_occurs p hp
  have pos : 1 ≤ minDegree p hp := by
    obtain ⟨K, fK, nK, x, y, he, _⟩ := h
    rw [← he]
    exact Module.finrank_pos
  exact ⟨invert_bound pos (minDegree_le p hp) (bound_of_occurs A S V h), minDegree_le p hp⟩

/-- The published one-generator height estimates and the supplied uniform abc hypothesis suffice. -/
theorem uniform_fermat (A : AbcInequalityRelative.Statement) (S : SilvermanEstimate) (V : VoutierEstimate)
    (p : ℕ) (hp : p.Prime) :
    (p:ℝ) / (((C:ℝ)+15)*(L p)^(E+3)) ≤ minDegree p hp ∧ minDegree p hp ≤ p :=
  minimum_degree A (silverman_tower_of_estimate S) (voutier_of_estimate V) p hp

end UniformFermat
