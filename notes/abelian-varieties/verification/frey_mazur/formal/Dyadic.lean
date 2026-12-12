import frey_mazur.formal.DiscSeries

set_option autoImplicit false
noncomputable section
namespace Coleman.Dyadic
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def s (k : ℕ) (x : E) := ((2 : ℝ)⁻¹ ^ k) • x

theorem norm (k : ℕ) (x : E) : ‖s k x‖ = (2 : ℝ)⁻¹ ^ k * ‖x‖ := by
  rw [s,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ k)]

theorem contract (k : ℕ) (x : E) : ‖s k x‖ ≤ ‖x‖ := by
  rw [norm]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num) : (2 : ℝ)⁻¹ ^ k ≤ 1) (norm_nonneg _)).trans (one_mul _).le

theorem tendsto (x : E) : Tendsto (fun k => s k x) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)
  simpa [s] using h.smul_const x

theorem twice (k : ℕ) (x : E) : s (k+1) x + s (k+1) x = s k x := by
  rw [← two_smul ℝ,s,pow_succ',mul_smul,smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

theorem advance (k : ℕ) (x : E) : s k (s 1 x) = s (k+1) x := by
  rw [s,s,s,smul_smul,pow_one,pow_succ]

theorem diff (k : ℕ) : Differentiable ℂ (s (E := E) k) := by
  unfold s
  simp only [← Complex.coe_smul]
  fun_prop

def t (f : E → ℂ) (k : ℕ) (x : E) := (4 : ℂ)^k * f (s k x)

structure Cubic (f : E → ℂ) where
  C : ℝ
  R : ℝ
  pos : 0 < R
  nonneg : 0 ≤ C
  size : ∀ z, ‖z‖ ≤ R → ‖f z‖ ≤ C * ‖z‖^3
  hol : ∀ z, ‖z‖ ≤ R → DifferentiableAt ℂ f z

namespace Cubic
variable {f : E → ℂ} (h : Cubic f)

theorem sizeT (k : ℕ) (x : E) (hx : ‖s k x‖ ≤ h.R) :
    ‖t f k x‖ ≤ (2 : ℝ)⁻¹ ^ k * (h.C * ‖x‖ ^ 3) := by
  rw [t,norm_mul,norm_pow,show ‖(4 : ℂ)‖ = 4 by norm_num]
  apply (mul_le_mul_of_nonneg_left (h.size _ hx) (by positivity : (0 : ℝ) ≤ 4^k)).trans
  rw [norm,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  have e : (4 : ℝ)^k * ((2 : ℝ)⁻¹ ^ 3)^k = (2 : ℝ)⁻¹ ^ k := by
    rw [← mul_pow];norm_num
  rw [← e]
  exact le_of_eq (by ring)

include h in
theorem summable (x : E) : Summable (fun k => t f k x) := by
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).mul_right (h.C * ‖x‖ ^ 3))
  filter_upwards [(Dyadic.tendsto x).eventually (_root_.Metric.closedBall_mem_nhds _ h.pos)] with k hk
  exact h.sizeT k x (by rwa [dist_zero_right] at hk)

theorem series (x : E) (hx : ‖x‖ < h.R / 2) :
    DifferentiableAt ℂ (fun z => ∑' k, t f k z) x := by
  refine DiscSeries.series (t f) (half_pos h.pos)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).mul_right (h.C * h.R ^ 3)) ?_ x hx
  intro k z hz
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hz
  have b := (contract k z).trans hz
  exact ⟨((h.hol _ b).comp z (diff k z)).const_mul _,(h.sizeT k z b).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hz 3) h.nonneg) (by positivity))⟩

#print axioms sizeT
#print axioms summable
#print axioms series
end Cubic
end Coleman.Dyadic
end
