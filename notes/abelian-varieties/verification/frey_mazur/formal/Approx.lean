import frey_mazur.formal.Nodes

set_option autoImplicit false
noncomputable section
namespace Coleman.Approx
open Metric Real
open scoped NNReal
variable {f : ℂ → ℂ} {M : ℝ}

theorem coefficient (h : ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z‖ ≤ M) (n : ℕ) :
    ‖cauchyPowerSeries f 0 4 n‖ ≤ M * (4 : ℝ)⁻¹ ^ n := by
  have b : (∫ θ : ℝ in 0..2 * π, ‖f (circleMap 0 4 θ)‖) ≤ M * (2 * π) := by
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    simpa only [sub_zero,abs_of_pos (show 0 < 2 * π by positivity)] using
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 2 * π) (f := fun θ => ‖f (circleMap 0 4 θ)‖) (C := M) (fun θ _ => by
          rw [norm_norm]
          exact h _ (by simp))
  refine (norm_cauchyPowerSeries_le f 0 4 n).trans ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2 * π)⁻¹)).trans ?_
  rw [mul_comm M,inv_mul_cancel_left₀ (by positivity : 2 * π ≠ 0)]

theorem eval (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    (cauchyPowerSeries f 0 4 n fun _ => z) =
      z ^ n * (cauchyPowerSeries f 0 4 n fun _ => 1) := by
  simp [cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply]

theorem approx (h : ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z‖ ≤ M)
    (dif : DifferentiableOn ℂ f (closedBall 0 4)) (n : ℕ) :
    ∃ a : Fin n → ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z - Nodes.series a z‖ ≤ 2 * M * (4 : ℝ)⁻¹ ^ n := by
  let p := cauchyPowerSeries f 0 4
  refine ⟨fun i => p i fun _ => 1,fun z hz => ?_⟩
  have on : HasFPowerSeriesOnBall f p 0 (↑(4 : ℝ≥0)) :=
    DifferentiableOn.hasFPowerSeriesOnBall (R := 4) (by simpa using dif) (by norm_num)
  have inner : z ∈ Metric.eball (0 : ℂ) (↑(4 : ℝ≥0)) := by
    rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
    norm_num
    linarith
  have hs : HasSum (fun i => p i fun _ => z) (f z) := by
    simpa using on.hasSum inner
  have rest := (hasSum_nat_add_iff' n).mpr hs
  have b := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)
  have t := b.mul_left (M * (4 : ℝ)⁻¹ ^ n)
  have est := rest.norm_le_of_bounded t (by
    intro i
    rw [mul_assoc M,← pow_add,add_comm n]
    apply ((p (i+n)).le_opNorm _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (coefficient h _)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hz)
  have pp : Nodes.series (fun i : Fin n => p i fun _ => 1) z =
      ∑ i ∈ Finset.range n, p i fun _ => z := by
    rw [← Fin.sum_univ_eq_sum_range]
    unfold Nodes.series dotProduct
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (eval f i.val z).symm
  rw [pp]
  apply est.trans
  have m : 0 ≤ M := (norm_nonneg _).trans (h 0 (by simp))
  linarith [show 0 ≤ M * (4 : ℝ)⁻¹ ^ n by positivity]

#print axioms coefficient
#print axioms approx
end Coleman.Approx
end
