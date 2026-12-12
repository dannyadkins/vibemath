import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries


set_option autoImplicit false
noncomputable section
namespace Coleman.DiscSeries
open _root_.Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R C : ℝ}

theorem cauchy (f : E → ℂ) (hr : 0 < R) (hc : 0 ≤ C)
    (h : ∀ z, ‖z‖ ≤ 2 * R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ C)
    (x : E) (hx : ‖x‖ < R) : ‖fderiv ℂ f x‖ ≤ C / R := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hc hr.le)
  intro y hy
  let l := fun z : ℂ => x + z • y
  have d : Differentiable ℂ l := by unfold l;fun_prop
  have b (z : ℂ) (hz : z ∈ closedBall 0 R) := h (l z) (by
    rw [mem_closedBall,dist_zero_right] at hz
    apply (norm_add_le _ _).trans
    rw [norm_smul,hy,mul_one]
    linarith)
  have hd : DifferentiableOn ℂ (f ∘ l) (closure (_root_.Metric.ball 0 R)) :=
    fun z hz => ((b z (closure_ball_subset_closedBall hz)).1.comp z (d z)).differentiableWithinAt
  have k := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl
    (fun z hz => (b z (sphere_subset_closedBall hz)).2)
  have dl : HasDerivAt l y 0 := by
    simpa [l] using (((hasDerivAt_id' (0 : ℂ)).smul_const y).const_add x)
  have e := ((b 0 (mem_closedBall_self hr.le)).1.hasFDerivAt.comp_hasDerivAt 0 dl).deriv
  rw [e,show l 0 = x by simp [l]] at k
  exact k

theorem series (f : ℕ → E → ℂ) (hr : 0 < R) {u : ℕ → ℝ} (hu : Summable u)
    (h : ∀ i z, ‖z‖ ≤ 2 * R → DifferentiableAt ℂ (f i) z ∧ ‖f i z‖ ≤ u i)
    (x : E) (hx : ‖x‖ < R) : DifferentiableAt ℂ (fun z => ∑' i, f i z) x := by
  have o : (0 : E) ∈ _root_.Metric.ball 0 R := mem_ball_self hr
  have k (i : ℕ) := h i 0 (by rw [norm_zero];positivity)
  have m {y : E} (hy : y ∈ _root_.Metric.ball 0 R) : ‖y‖ < R := by
    rwa [mem_ball,dist_zero_right] at hy
  exact (hasFDerivAt_tsum_of_isPreconnected (f := f)
    (f' := fun i => fderiv ℂ (f i)) (hu.div_const R)
    isOpen_ball (convex_ball (0 : E) R).isPreconnected
    (fun i z hz => (h i z (by have := m hz;linarith)).1.hasFDerivAt)
    (fun i z hz => cauchy _ hr ((norm_nonneg _).trans (k i).2) (h i) z (m hz))
    o (.of_norm_bounded hu (fun i => (k i).2))
    (by rwa [mem_ball,dist_zero_right] : x ∈ _root_.Metric.ball 0 R)).differentiableAt

#print axioms cauchy
#print axioms series
end Coleman.DiscSeries
end
