import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatOcticTrace

/-- Cleared trace inequality for a prefix of k lattice coordinates
with sum s and sum of squares q, in the trace ball of radius squared B. -/
def excess (k s q B : ℤ) : ℤ := 29 * ((2*k+1)*q - 2*s^2) - (2*k+1)*B

/-- Pruning any infeasible prefix preserves every feasible full vector. -/
theorem parent_feasible {k s q B x : ℤ} (hk : 0 ≤ k)
    (hc : excess (k+1) (s+x) (q+x^2) B ≤ 0) : excess k s q B ≤ 0 := by
  have h1 : 0 ≤ 2*k+1 := by linarith
  have h3 : 0 < 2*k+3 := by linarith
  have hid : (2*k+1)*excess (k+1) (s+x) (q+x^2) B -
      (2*k+3)*excess k s q B = 29*((2*k+1)*x-2*s)^2 := by unfold excess; ring
  by_contra! hn
  have hleft := mul_nonpos_of_nonneg_of_nonpos h1 hc
  have hright := mul_pos h3 hn
  nlinarith only [hid, hleft, hright, sq_nonneg ((2*k+1)*x-2*s)]

/-- At fourteen coordinates the test is exactly the cyclotomic trace form. -/
theorem full_feasible (s q B : ℤ) : excess 14 s q B ≤ 0 ↔ 29*q-2*s^2 ≤ B := by
  unfold excess
  constructor <;> intro h <;> linarith

/-- Putting a coordinate first gives the search interval used by the enumeration. -/
theorem coordinate_bound {x B : ℤ} (h : excess 1 x (x^2) B ≤ 0) : 29*x^2 ≤ 3*B := by
  unfold excess at h
  linarith

#print axioms parent_feasible
#print axioms full_feasible
#print axioms coordinate_bound

end FermatOcticTrace
