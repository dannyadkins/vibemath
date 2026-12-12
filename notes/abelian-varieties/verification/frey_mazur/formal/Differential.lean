import frey_mazur.formal.Taylor
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
namespace Coleman.Differential
open Filter Topology _root_.Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A quadratic remainder on a neighborhood of the origin. -/
theorem quadratic {f : E → F} (h : ContDiffAt ℝ 2 f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 0,
      ‖f z - f 0 - fderiv ℝ f 0 z‖ ≤ C * ‖z‖^2 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := h.fderiv_right (by norm_num)
  obtain ⟨K,S,hS,lip⟩ := hd.exists_lipschitzOnWith
  have d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x :=
    (h.eventually (by norm_num)).mono fun _ hx => hx.differentiableAt (by norm_num)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hS d)
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with z hz
  have hz' : ‖z‖ < r := by simpa [mem_ball] using hz
  let B := closedBall (0 : E) ‖z‖
  have small : B ⊆ _root_.Metric.ball (0 : E) r := closedBall_subset_ball hz'
  have der (x : E) (hx : x ∈ B) : DifferentiableAt ℝ f x := (sub (small hx)).2
  have b (x : E) (hx : x ∈ B) : ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ K * ‖z‖ := by
    rw [← dist_eq_norm]
    exact (lip.dist_le_mul _ (sub (small hx)).1 _ (mem_of_mem_nhds hS)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg)
  have e := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le' der b
    (mem_closedBall_self (norm_nonneg z)) (show z ∈ B by simp [B,mem_closedBall])
  simpa only [sub_zero,pow_two,← mul_assoc] using e

#print axioms quadratic

theorem identity_defect {f : E × E → E} (h : ContDiffAt ℝ 2 f 0)
    (left : ∀ᶠ x in 𝓝 0, f (x,0) = x) (right : ∀ᶠ y in 𝓝 0, f (0,y) = y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : E × E in 𝓝 0, ‖f z - (z.1 + z.2)‖ ≤ C * ‖z‖^2 := by
  obtain ⟨C,cp,est⟩ := quadratic h
  have zero : f 0 = 0 := left.self_of_nhds
  let a := fun z : E × E => (z.1,(0 : E))
  let b := fun z : E × E => ((0 : E),z.2)
  have ta : Tendsto a (𝓝 0) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).tendsto (0 : E × E)
  have tb : Tendsto b (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_snd).tendsto (0 : E × E)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [est,ta.eventually est,tb.eventually est,
    (continuous_fst.tendsto (0 : E × E)).eventually left,
    (continuous_snd.tendsto (0 : E × E)).eventually right] with z hz ha hb h₁ h₂
  let D := fderiv ℝ f 0
  have bound (x : E × E) (hx : ‖x‖ ≤ ‖z‖)
      (e : ‖f x - f 0 - D x‖ ≤ C * ‖x‖^2) : ‖f x - D x‖ ≤ C * ‖z‖^2 := by
    rw [zero,sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) cp)
  have aa := bound (a z) (by simp [a,Prod.norm_def]) ha
  have bb := bound (b z) (by simp [b,Prod.norm_def]) hb
  have zz := bound z le_rfl hz
  have sum : D (a z) + D (b z) = D z := by rw [← map_add];simp [a,b]
  have eq : f z - (z.1 + z.2) =
      (f z - D z) - ((f (a z) - D (a z)) + (f (b z) - D (b z))) := by
    rw [show f (a z) = z.1 from h₁,show f (b z) = z.2 from h₂,← sum]
    abel
  rw [eq]
  exact (norm_sub_le _ _).trans ((add_le_add zz ((norm_add_le _ _).trans (add_le_add aa bb))).trans
    (le_of_eq (by ring)))

#print axioms identity_defect

variable {Y : Type} [NormedAddCommGroup Y]

def law (e : OpenPartialHomeomorph E Y) (z : E × E) : E := e.symm (e z.1 + e z.2)

/-- Local coordinates bilipschitz for the invariant distance, in which
the group operation is twice continuously differentiable at the origin. -/
structure Frame (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] where
  e : OpenPartialHomeomorph E Y
  origin : 0 ∈ e.source
  zero : e 0 = 0
  lip : ∃ K, ∃ S ∈ 𝓝 (0 : E), LipschitzOnWith K e S
  inv : ∃ K, ∃ S ∈ 𝓝 (0 : Y), LipschitzOnWith K e.symm S
  twice : ContDiffAt ℝ 2 (law e) 0

namespace Frame
variable (T : Frame E Y)

theorem lower : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 0, ‖x‖ ≤ K * ‖T.e x‖ := by
  obtain ⟨K,S,hs,h⟩ := T.inv
  have ht : Tendsto T.e (𝓝 0) (𝓝 0) := T.zero ▸ T.e.continuousAt T.origin
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [T.e.open_source.mem_nhds T.origin,ht hs] with x hx he
  have d := h.dist_le_mul _ he (T.e 0) (T.zero.symm ▸ mem_of_mem_nhds hs)
  rw [T.e.left_inv hx,T.e.left_inv T.origin,T.zero,dist_zero_right,dist_zero_right] at d
  exact d

theorem estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : E × E in 𝓝 0,
    dist (T.e (z.1+z.2)) (T.e z.1 + T.e z.2) ≤ C * ‖z‖^2 := by
  have sn := T.e.open_source.mem_nhds T.origin
  have l : ∀ᶠ x in 𝓝 (0 : E), law T.e (x,0) = x := by
    filter_upwards [sn] with x hx
    simp [law,T.zero,T.e.left_inv hx]
  have r : ∀ᶠ y in 𝓝 (0 : E), law T.e (0,y) = y := by
    filter_upwards [sn] with x hx
    simp [law,T.zero,T.e.left_inv hx]
  obtain ⟨C,hc,hd⟩ := identity_defect T.twice l r
  obtain ⟨K,S,hs,h⟩ := T.lip
  have e0 : law T.e 0 = 0 := l.self_of_nhds
  have ht : Tendsto (law T.e) (𝓝 0) (𝓝 0) := by
    simpa only [e0] using T.twice.continuousAt.tendsto
  have add : Tendsto (fun z : E × E => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    have u : Continuous (fun z : E × E => z.1 + z.2) := continuous_fst.add continuous_snd
    simpa using u.tendsto 0
  have t : ContinuousAt T.e 0 := T.e.continuousAt T.origin
  have total : Tendsto (fun z : E × E => T.e z.1 + T.e z.2) (𝓝 0) (𝓝 (T.e 0)) := by
    have tf : Tendsto (fun z : E × E => T.e z.1) (𝓝 0) (𝓝 (T.e 0)) :=
      t.tendsto.comp (continuous_fst.tendsto (0 : E × E))
    have ts : Tendsto (fun z : E × E => T.e z.2) (𝓝 0) (𝓝 (T.e 0)) :=
      t.tendsto.comp (continuous_snd.tendsto (0 : E × E))
    have h0 : T.e 0 + T.e 0 = T.e 0 := by simp [T.zero]
    exact h0 ▸ tf.add ts
  refine ⟨K*C,mul_nonneg K.coe_nonneg hc,?_⟩
  filter_upwards [hd,ht hs,add hs,total (T.e.open_target.mem_nhds (T.e.map_source T.origin))]
    with z hz h1 h2 h3
  have u := h.dist_le_mul (law T.e z) h1 (z.1+z.2) h2
  rw [dist_eq_norm (law T.e z),law,T.e.right_inv h3,dist_comm] at u
  rw [mul_assoc]
  exact u.trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
end Frame

theorem prescribed {n : ℕ} (T : Frame (Fin n → ℝ) Y) :
    ∃ S : Taylor.Coordinates n Y, S.e = T.e := by
  obtain ⟨K,hK,lo⟩ := T.lower
  obtain ⟨C,hC,hi⟩ := T.estimate
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp hi
  refine ⟨⟨T.e,T.origin,T.zero,max K C,r,hr,?_,?_⟩,rfl⟩
  · exact lo.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  intro x y h
  have m : ‖(x,y)‖ ≤ ‖x‖ + ‖y‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg y)) (le_add_of_nonneg_left (norm_nonneg x))
  have inB : (x,y) ∈ _root_.Metric.ball 0 r := by rw [mem_ball,dist_zero_right];exact m.trans_lt h
  exact (e inB).trans (mul_le_mul (le_max_right _ _)
    (pow_le_pow_left₀ (norm_nonneg _) m _) (sq_nonneg _) (hC.trans (le_max_right _ _)))

theorem frame {n : ℕ} (T : Frame (Fin n → ℝ) Y) : Nonempty (Taylor.Coordinates n Y) :=
  ⟨(prescribed T).choose⟩

#print axioms prescribed
#print axioms Frame.lower
#print axioms Frame.estimate
#print axioms frame
end Coleman.Differential
end
