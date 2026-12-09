import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

namespace FiniteFermatConic

noncomputable abbrev slope : ℝ := 20001/10000
noncomputable abbrev k : ℝ := 10001/5000
noncomputable abbrev c : ℝ := 49999/100000

/-- Uniform finite-exponent version of the orbit inequality from slope-two abc. -/
theorem orbit_constraint {z v gap : ℝ} (hz : 0 ≤ z) (hv : 1/8 ≤ v)
    (hg : gap ≤ 1/500000) (h : slope*z/4-1/1000000 ≤ (slope*z-1+gap)*v) :
    49/100 < z ∧ c*z ≤ (k*z-1)*v := by
  have vpos : 0 ≤ v := by linarith
  have zlb : 49/100 < z := by
    by_contra! hsmall
    have hcoeff : slope*z-1+gap ≤ -(1/100 : ℝ) := by
      unfold slope
      linarith
    have hp := mul_le_mul_of_nonneg_right hcoeff vpos
    unfold slope at h
    linarith
  have hcoeff : slope*z-1+gap ≤ k*z-1 := by unfold slope k; linarith
  refine ⟨zlb, ?_⟩
  have hleft : c*z ≤ slope*z/4-1/1000000 := by unfold c slope; linarith
  exact hleft.trans (h.trans (mul_le_mul_of_nonneg_right hcoeff vpos))

/-- Each orbit spends almost half the total available height. -/
theorem orbit_cost {z v : ℝ} (hz : 49/100 < z) (hv : 0 ≤ v)
    (h : c*z ≤ (k*z-1)*v) : 4998/10000 < z*v := by
  have hz0 : 0 ≤ z := by linarith
  have hd : 0 < k*z-1 := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonpos_of_nonneg hn hv
    have hzneg := h.trans hn'
    unfold c at hzneg
    linarith only [hzneg, hz]
  have hm := mul_le_mul_of_nonneg_left h hz0
  have hs : (4998/10000 : ℝ)*(k*z-1) < c*z^2 := by
    unfold c k
    nlinarith [sq_nonneg (2*(49999/100000 : ℝ)*z - (4998/10000 : ℝ)*(10001/5000))]
  apply lt_of_mul_lt_mul_right (a := k*z-1) _ hd.le
  exact hs.trans_le (by convert hm using 1 <;> ring)

theorem large_orbit_cost {z v : ℝ} (hz : 53/50 ≤ z)
    (h : c*z ≤ (k*z-1)*v) : 501/1000 < z*v := by
  have hz0 : 0 ≤ z := by linarith
  have hd : 0 ≤ k*z-1 := by unfold k; linarith
  have hm := mul_le_mul_of_nonneg_left h hz0
  have hs : (501/1000 : ℝ)*(k*z-1) < c*z^2 := by
    unfold c k
    nlinarith [sq_nonneg (z-53/50)]
  apply lt_of_mul_lt_mul_right (a := k*z-1) _ hd
  exact hs.trans_le (by convert hm using 1 <;> ring)

/-- A point of degree below p on an auxiliary cubic or quartic. -/
theorem small_orbit_cost {z v : ℝ} (hz : 49/100 < z) (hsmall : z ≤ 2/3)
    (hv : 0 ≤ v) (h : c*z ≤ (k*z-1)*v) : 501/1000 < z*v := by
  have hz0 : 0 ≤ z := by linarith
  have hd : 0 ≤ k*z-1 := by
    by_contra! hn
    have hneg := h.trans (mul_nonpos_of_nonpos_of_nonneg hn.le hv)
    unfold c at hneg
    linarith
  have hm := mul_le_mul_of_nonneg_left h hz0
  have hs : (501/1000 : ℝ)*(k*z-1) < c*z^2 := by
    unfold c k
    nlinarith [sq_nonneg (z-2/3)]
  apply lt_of_mul_lt_mul_right (a := k*z-1) _ hd
  exact hs.trans_le (by convert hm using 1 <;> ring)

#print axioms small_orbit_cost

/-- Upper discriminant using the two degrees and their joint height budget. -/
theorem two_orbit_upper {x y u v D : ℝ}
    (hx : x ≤ 53/50) (hy : y ≤ 53/50)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : u+v ≤ 100001/100000)
    (hs : 1999/1000 ≤ x+y)
    (hD : D ≤ x*u + y*v - (x^2+y^2)/4 + 1/1000) :
    D < 57/100 := by
  have h1 := mul_le_mul_of_nonneg_right hx hu
  have h2 := mul_le_mul_of_nonneg_right hy hv
  have h3 : (1999/1000 : ℝ)^2 ≤ (x+y)^2 :=
    sq_le_sq' (by linarith) hs
  nlinarith [sq_nonneg (x-y)]

/-- The finite lower bound, with both abc errors retained. -/
theorem ramification_lower {n m D : ℝ}
    (hn : (999999/1000000 : ℝ) ≤ n) (hm : 1/4 ≤ m)
    (hD : (18/25)*n^2*(1-122/1000) - (8/5)/(17011*m) - 4/1000000 ≤ D) :
    63/100 < D := by
  have hn2 : (999999/1000000 : ℝ)^2 ≤ n^2 :=
    sq_le_sq' (by linarith) hn
  have hfrac : (8/5 : ℝ)/(17011*m) ≤ (8/5)/(17011*(1/4)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  linarith

#print axioms orbit_constraint
#print axioms orbit_cost
#print axioms large_orbit_cost
#print axioms two_orbit_upper
#print axioms ramification_lower
/-- Retain the nearly equal minimal costs of both split factors. -/
theorem budget_upper {x y u v D : ℝ}
    (hx : x ≤ 53/50) (hy : y ≤ 53/50)
    (hu : 4998/10000 ≤ u) (hv : 4998/10000 ≤ v)
    (ht : u+v ≤ 100001/100000) (hs : 1999/1000 ≤ x+y) (hs' : x+y ≤ 2)
    (hD : D ≤ x*u + y*v - (x^2+y^2)/4 + 1/1000) :
    D < 503/1000 := by
  have h1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hv)
  have h3 : (1999/1000 : ℝ)^2 ≤ (x+y)^2 := sq_le_sq' (by linarith) hs
  nlinarith [sq_nonneg (x-y)]

/-- The two lower comparisons at abc radical slope 6/5 yield (5/6)(2/3). -/
theorem coarse_lower {n m D : ℝ}
    (hn : (999999/1000000 : ℝ) ≤ n) (hm : 1/4 ≤ m)
    (hD : (5/9)*n^2*(1-21/1000) - (4/3)/(100003*m) - 4/1000000 ≤ D) :
    54/100 < D := by
  have hn2 : (999999/1000000 : ℝ)^2 ≤ n^2 := sq_le_sq' (by linarith) hn
  have hfrac : (4/3 : ℝ)/(100003*m) ≤ (4/3)/(100003*(1/4)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  linarith

theorem sample_prime : Nat.Prime 100003 := by norm_num

/-- The unconditional critical-height estimate leaves only the simple-valuation
coefficient 3/5 from the radical slope 5/4. Here t=(p-1)/p. -/
theorem critical_height_lower {t D : ℝ} (ht : (999999/1000000 : ℝ) ≤ t)
    (hD : (3/5)*t*(t-1/1000000)-2/1000000 ≤ D) : 59/100 < D := by
  have hs := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ t + 999998/1000000 by linarith)
  nlinarith

#print axioms budget_upper
#print axioms coarse_lower
#print axioms sample_prime
#print axioms critical_height_lower
end FiniteFermatConic
