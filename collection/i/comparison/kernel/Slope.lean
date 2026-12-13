import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Radius

/-- Normalized outward derivative, d = local degree on each
boundary edge, b = number of edges, n = connected degree. -/
theorem branch_identity (n d b e g s : ℝ)
    (degree : b*d = n)
    (rh : 2*g-2+2*n = n-n/e + b*(2*d-2-(-d*s+d-1))) :
    n*s = 2*g-2+n/e+b := by
  have t : b*d*s = n*s := by rw [degree]
  linarith only [degree, t, rh]

theorem slope_gap (n e g b s : ℝ) (he : 0 < e) (hn : 2*e ≤ n)
    (hg : 0 ≤ g) (hb : 1 ≤ b) (rh : n*s = 2*g-2+n/e+b) :
    1 ≤ 2*e*s := by
  have hp : 0 < n := by linarith
  have h := div_mul_cancel₀ n (ne_of_gt he)
  have t := congrArg (fun z : ℝ => z * e) rh
  have ge := mul_nonneg hg he.le
  have be := mul_le_mul_of_nonneg_right hb he.le
  apply le_of_mul_le_mul_left _ hp
  linarith only [ge,be,t,h,hn]

/-- Sum of all edge contributions over log base p length L.
The input inequalities here are multiplied out. -/
theorem radius_bound (p w L delta : ℝ) (hp : 2 ≤ p) (hw : 0 ≤ w)
    (hs : L ≤ 2*p*(delta - 1))
    (hu : (p-1)*(delta-1) ≤ w) : L ≤ 4*w := by
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ p-1 by linarith)
  have hx := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*p by linarith)
  have hy := mul_le_mul_of_nonneg_right hp hw
  apply le_of_mul_le_mul_left _ (show 0 < p-1 by linarith)
  linarith only [ht,hx,hy]

#print axioms branch_identity
#print axioms slope_gap
#print axioms radius_bound
end Radius
