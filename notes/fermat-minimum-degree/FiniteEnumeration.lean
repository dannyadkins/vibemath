import UniformFermat.Radical
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Tactic

namespace FermatFiniteEnumeration
open NumberField Module AbcInequalityRelative.AbcStatement
open AbcInequalityRelative.Arithmetic.FixedDegree

/-- Uniform numerical slack from keeping the full relation lattice. -/
theorem fixed_degree_slack {p m : ℝ} (hp : 11 ≤ p) (hm : (p-3)*(p-5) ≤ 8*m) :
    (11/10 : ℝ)*(p-2*m/p) ≤ p-1/10 := by
  have e : 0 < p := by linarith
  have h : p^2+p ≤ 22*m := by
    nlinarith only [hm, mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ 7*p-15 by linarith)]
  field_simp [ne_of_gt e]
  nlinarith

/-- Apply just the supplied fixed-relative-degree inequality over the
rational base. The field discriminant estimate and projective height comparisons
are the geometric inputs. The radical bound follows from the Fermat equation. -/
theorem height_from_fixed_degree (abc : AbcRelativeFixedDegree)
    (K : Type) [Field K] [NumberField K] (x y : K) (p d : ℕ) (η m : ℝ)
    (hp : 11 ≤ p) (hd : finrank ℚ K = d) (hn : 0 ≤ η)
    (hx : x ≠ 0) (hy : y ≠ 0) (eqn : x^p + y^p = 1)
    (hm : ((p:ℝ)-3)*(p-5) ≤ 8*m)
    (power : p*η ≤ absoluteLogHeight (x^p)+Real.log 2)
    (heightX : absoluteLogHeight x ≤ η) (heightY : absoluteLogHeight y ≤ η)
    (disc : Real.log |(discr K : ℝ)| / finrank ℚ K ≤
      ((p:ℝ)-3-2*m/p)*η+16*(p:ℝ)^3) :
    η ≤ 10*((2:ℝ)^(2^((d+3).factorial^160*11^2):ℕ)+18*(p:ℝ)^3+1) := by
  have hx' : x^p ≠ 1 := by
    intro h
    have z : y^p = 0 := by linear_combination eqn - h
    exact pow_ne_zero p hy z
  have rad := UniformFermat.radical_three_heights hx hy eqn
  have a := abc d 9 ℚ K hd (x^p) (pow_ne_zero p hx) hx'
  simp only [Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, finrank_self,
    Nat.cast_one, zero_div, add_zero, zero_add, one_pow, mul_one, Nat.cast_pow,
    Nat.cast_ofNat] at a
  norm_num at a
  have e : (11:ℝ) ≤ p := by exact_mod_cast hp
  have s := mul_le_mul_of_nonneg_right (fixed_degree_slack e hm) hn
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pos : 0 ≤ (p:ℝ)^3 := by positivity
  rw [Real.log_abs] at disc
  push_cast at *
  nlinarith only [a, power, rad, heightX, heightY, disc, s, l, pos]

/-- A second independent relation improves the discriminant coefficient when
all forms through the orbit have finite common zero locus. -/
theorem two_relation_gain {n j : ℝ} (hj : 0 < j) (hn : 2*j < n) :
    0 < 1/j - 2/n := by
  have h : 0 < n := by linarith
  field_simp
  nlinarith

/-- At the two equality cases one last successive minimum supplies the gap. -/
theorem endpoint_coefficients :
    (2*3 - 2*(4-1)/8 - 1/3 : ℝ) = 5-1/12 ∧
    (2*5 - 2*(11-1)/11 - 1/5 : ℝ) = 8-1/55 := by
  norm_num

/-- Turn the Belyi lower bound and the field discriminant upper bound
into an explicit height ceiling on a general plane curve. -/
theorem plane_height_bound {n e δ η Δ b c₁ c₂ c₄ C : ℝ}
    (hδ : 0 ≤ δ) (gap : 0 < n - 3 - b - δ*(e+b))
    (curve : (n-3-δ*e)*η ≤ (1+δ)*Δ+C+c₁+(1+δ)*c₂)
    (disc : Δ ≤ b*η+c₄) :
    η ≤ (C+c₁+(1+δ)*(c₂+c₄))/(n-3-b-δ*(e+b)) := by
  apply (le_div_iff₀ gap).mpr
  have h := mul_le_mul_of_nonneg_left disc (show 0 ≤ 1+δ by linarith)
  linarith only [curve, h]

/-- Even curve degree at the upper finite degree and the next degree. -/
theorem even_curve_gaps {n : ℝ} (hn : 0 < n) :
    (n-3) - ((n-2)-2*((n^2-6*n+16)/8)/n) = (n-2)*(n-8)/(4*n) ∧
    (n-3) - ((n-2)-2*((n^2-6*n+8)/8)/n) = (n^2-10*n+8)/(4*n) := by
  constructor <;> field_simp <;> ring

/-- Odd curve degree at the gonality boundary. -/
theorem odd_curve_boundary_gap {n : ℝ} (hn : 0 < n) :
    (n-3) - ((n-1)-2*((n^2-4*n+11)/8)/n) = (n-1)*(n-11)/(4*n) := by
  field_simp
  ring

#print axioms plane_height_bound
#print axioms even_curve_gaps
#print axioms odd_curve_boundary_gap
#print axioms two_relation_gain
#print axioms endpoint_coefficients
#print axioms fixed_degree_slack
#print axioms height_from_fixed_degree
end FermatFiniteEnumeration
