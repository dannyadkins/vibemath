module

public import UniformFermat.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace UniformFermat
open AbcInequalityRelative NumberField Real Module
open AbcInequalityRelative.AbcStatement
def E : ℕ := 2^60
def slopeTwoConstant (t : ℕ) : ℕ := 2 ^ (4096 * (t + 1)) ^ 864
def C : ℕ := slopeTwoConstant 0
def L (d : ℕ) : ℝ := 2 + Real.log d

theorem one_le_L {d : ℕ} (hd : 1 ≤ d) : 1 ≤ L d := by
  have h := Real.log_nonneg (show 1 ≤ (d : ℝ) by exact_mod_cast hd)
  unfold L
  linarith

theorem L_mono {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) : L d ≤ L e := by
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (d : ℝ) ≤ e := by exact_mod_cast hde
  unfold L
  linarith [Real.log_le_log h he]

/-- Arithmetic after the three height estimates. No constants depend on the field. -/
theorem numerical {d p : ℕ} {H R D : ℝ} (hd : 1 ≤ d) (hH : 0 < H)
    (rad : R ≤ 4*H) (disc : D ≤ 2*((d : ℝ)-1)*H + Real.log d)
    (small : 1 ≤ (d : ℝ)*(L d)^3*H)
    (abc : (p : ℝ)*H ≤ 3*R + 3*D + (C : ℝ)*(1+Real.log d)^E) :
    (p : ℝ) ≤ ((C : ℝ)+15)*d*(L d)^(E+3) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl := one_le_L hd
  have hlog := Real.log_nonneg hd'
  have hp1 : (1+Real.log d)^E ≤ (L d)^E :=
    pow_le_pow_left₀ (by linarith) (by unfold L; linarith) _
  have hp2 : Real.log d ≤ (L d)^E := calc
    Real.log d ≤ L d := by unfold L; linarith
    _ = (L d)^1 := (pow_one _).symm
    _ ≤ (L d)^E := pow_le_pow_right₀ hl (by decide)
  have hE : 1 ≤ (L d)^(E+3) := one_le_pow₀ hl
  have hc0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have rem : (C : ℝ) * (1+Real.log d)^E ≤ (C : ℝ)*(L d)^E :=
    mul_le_mul_of_nonneg_left hp1 hc0
  have first : (p : ℝ)*H ≤ 12*d*H + ((C : ℝ)+3)*(L d)^E := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') hH.le]
  have scale : ((C : ℝ)+3)*(L d)^E ≤ ((C : ℝ)+3)*(L d)^E*((d : ℝ)*(L d)^3*H) :=
    le_mul_of_one_le_right (by positivity) small
  have front : 12*d*H ≤ 12*d*H*(L d)^(E+3) :=
    le_mul_of_one_le_right (by positivity) hE
  apply (le_of_mul_le_mul_right ?_ hH)
  calc
    _ ≤ _ := first
    _ ≤ _ := add_le_add front scale
    _ = _ := by rw [pow_add]; ring

/-- Inverting the degree bound for degrees at most p, as applies to the minimum. -/
theorem invert_bound {p d : ℕ} (hd : 1 ≤ d) (hdp : d ≤ p)
    (h : (p : ℝ) ≤ ((C : ℝ)+15)*d*(L d)^(E+3)) :
    (p : ℝ) / (((C : ℝ)+15)*(L p)^(E+3)) ≤ d := by
  have hl := one_le_L (hd.trans hdp)
  apply (div_le_iff₀ (by positivity : 0 < ((C : ℝ)+15)*(L p)^(E+3))).2
  calc
    _ ≤ _ := h
    _ ≤ ((C : ℝ)+15)*d*(L p)^(E+3) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ ((by linarith [one_le_L hd]) : 0 ≤ L d) (L_mono hd hdp) _
    _ = _ := by ring

end UniformFermat
