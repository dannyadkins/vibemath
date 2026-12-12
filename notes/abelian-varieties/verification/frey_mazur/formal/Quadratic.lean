import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Quadratic
open Filter Topology
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]

/-- A quadratic defect estimate for local coordinates, extended arbitrarily
outside the coordinate neighborhood when the group is compact. -/
structure Estimate (E Y : Type) [NormedAddCommGroup E] [NormedAddCommGroup Y] where
  e : E → Y
  zero : e 0 = 0
  cont : ContinuousAt e 0
  C : ℝ
  pos : 0 < C
  defect : ∀ x y, dist (e (x+y)) (e x + e y) ≤ C * (‖x‖ + ‖y‖)^2

namespace Estimate
variable (H : Estimate E Y)

def approx (x : E) (j : ℕ) := (2^j : ℕ) • H.e ((1/2 : ℝ)^j • x)

theorem defect_bound (x y : E) (j : ℕ) :
    dist (H.approx (x+y) j) (H.approx x j + H.approx y j) ≤
      H.C * (‖x‖ + ‖y‖)^2 * (1/2 : ℝ)^j := by
  let c := (1/2 : ℝ)^j
  have hc : 0 < c := by unfold c; positivity
  have h : dist (H.e (c • x + c • y)) (H.e (c • x) + H.e (c • y)) ≤
      H.C * (c * ‖x‖ + c * ‖y‖)^2 := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hc] using H.defect (c • x) (c • y)
  rw [approx,approx,approx,smul_add,← smul_add (2^j : ℕ),dist_eq_norm,← smul_sub]
  refine norm_nsmul_le.trans ?_
  rw [← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2^j : ℕ) : ℝ))).trans ?_
  have cancel : (2 : ℝ)^j * c = 1 := by unfold c; rw [← mul_pow];norm_num
  push_cast
  change (2 : ℝ)^j * (H.C * (c * ‖x‖ + c * ‖y‖)^2) ≤ H.C * (‖x‖ + ‖y‖)^2 * c
  exact le_of_eq (by linear_combination H.C * (‖x‖ + ‖y‖)^2 * c * cancel)

theorem step (x : E) (j : ℕ) :
    dist (H.approx x j) (H.approx x (j+1)) ≤ H.C * ‖x‖^2 * (1/2 : ℝ)^j := by
  let u := (1/2 : ℝ) • x
  have add : u + u = x := by unfold u;rw [← add_smul];norm_num
  have d : ‖u‖ + ‖u‖ = ‖x‖ := by unfold u;rw [norm_smul,Real.norm_eq_abs];norm_num;ring
  have e : H.approx x (j+1) = H.approx u j + H.approx u j := by
    rw [approx,approx,pow_succ,pow_succ,mul_smul,mul_smul,two_smul,smul_add]
  rw [e]
  simpa only [add,d] using H.defect_bound u u j

variable [CompleteSpace Y]

theorem converges (x : E) : ∃ y, Tendsto (H.approx x) atTop (𝓝 y) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2 : ℝ) < 1) (H.step x))

def lift (x : E) := (H.converges x).choose

theorem limit (x : E) : Tendsto (H.approx x) atTop (𝓝 (H.lift x)) :=
  (H.converges x).choose_spec

theorem additive (x y : E) : H.lift (x+y) = H.lift x + H.lift y := by
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).const_mul (H.C * (‖x‖ + ‖y‖)^2)
  rw [mul_zero] at b
  apply tendsto_nhds_unique _ ((H.limit x).add (H.limit y))
  exact (H.limit (x+y)).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (H.defect_bound x y) b)

def exp : E →+ Y where
  toFun := H.lift
  map_zero' := by simpa using (H.additive 0 0).symm
  map_add' := H.additive

theorem close (x : E) : dist (H.e x) (H.exp x) ≤ 2 * H.C * ‖x‖^2 := by
  have e := dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num : (1/2 : ℝ) < 1)
    (H.step x) (H.limit x)
  rw [show H.approx x 0 = H.e x by simp [approx],
    show H.C * ‖x‖^2 / (1 - 1/2) = 2 * H.C * ‖x‖^2 by ring] at e
  exact e

theorem continuous : Continuous H.exp := by
  apply continuous_of_continuousAt_zero
  have t : Tendsto (fun x : E => 2 * H.C * ‖x‖^2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : E => 2 * H.C * ‖x‖^2) := by fun_prop
    simpa using h.tendsto 0
  rw [ContinuousAt,map_zero,← H.zero]
  exact H.cont.tendsto.congr_dist (squeeze_zero (fun _ => dist_nonneg) H.close t)

#print axioms defect_bound
#print axioms step
#print axioms exp
#print axioms close
#print axioms continuous
end Estimate
end Coleman.Quadratic
end
