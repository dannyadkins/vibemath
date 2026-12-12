import frey_mazur.formal.Dyadic
import Mathlib.Analysis.Complex.Schwarz


set_option autoImplicit false
noncomputable section
namespace Coleman.ThirdOrder
open Filter Topology _root_.Metric Asymptotics
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ} {R : ℝ}

theorem flat (h : DifferentiableAt ℂ g 0) (e : ∀ᶠ z in 𝓝 (0 : E), g (-z) = g z) :
    (g · - g 0) =o[𝓝 (0 : E)] (fun z => ‖z - 0‖ ^ 1) := by
  let L := fderiv ℂ g 0
  have k : HasFDerivAt (fun z => g (-z)) (L.comp (- ContinuousLinearMap.id ℂ E)) 0 :=
    (show HasFDerivAt g L (- (0 : E)) by rw [neg_zero];exact h.hasFDerivAt).comp 0
      (hasFDerivAt_id (𝕜 := ℂ) (0 : E)).neg
  have q : L = 0 := by
    have a := h.hasFDerivAt.unique (k.congr_of_eventuallyEq (EventuallyEq.symm e))
    ext1 z
    have b : L z = - L z := (congrArg (fun u : E →L[ℂ] ℂ => u z) a).trans (map_neg L z)
    change L z = 0
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [two_mul,mul_zero]
    exact neg_eq_iff_add_eq_zero.mp b.symm
  have r : HasFDerivAt g (0 : E →L[ℂ] ℂ) 0 := q ▸ (show HasFDerivAt g L 0 from h.hasFDerivAt)
  simpa using r.isLittleO.norm_right

theorem double (hr : 0 < R)
    (h : ∀ z ∈ _root_.Metric.ball (0 : E) R, DifferentiableAt ℂ g z ∧
      ‖g z‖ ≤ 1 ∧ g (-z) = g z) (hg : g 0 = 0)
    (x : E) (hx : x ∈ _root_.Metric.ball (0 : E) R) :
    ‖g x‖ ≤ (‖x‖ / R) ^ 2 := by
  have a := flat (h 0 (mem_ball_self hr)).1 (by
    filter_upwards [ball_mem_nhds 0 hr] with z hz
    exact (h z hz).2.2)
  have d : DifferentiableOn ℂ g (_root_.Metric.ball 0 R) := fun z hz =>
    (h z hz).1.differentiableWithinAt
  have m : Set.MapsTo g (_root_.Metric.ball 0 R) (closedBall (g 0) 1) := by
    intro z hz
    rw [mem_closedBall,hg,dist_zero_right]
    exact (h z hz).2.1
  simpa only [hg,dist_zero_right,one_mul] using
    Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO d m a hx

#print axioms flat
#print axioms double

variable {f : E × E → ℂ}

theorem bound (hr : 0 < R) (h : ∀ z : E × E, ‖z‖ < R →
    DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ 1 ∧ f (z.1,0) = 0 ∧ f (0,z.2) = 0 ∧
    f (z.1,-z.2) = f z) (z : E × E) (hz : ‖z‖ < R) :
    ‖f z‖ ≤ (1 / R ^ 3) * ‖z‖^3 := by
  have u (x y : E) (a : ‖x‖ < R) (b : ‖y‖ < R) := h (x,y) (by rw [Prod.norm_def];exact max_lt a b)
  have hx := (max_lt_iff.mp (show max ‖z.1‖ ‖z.2‖ < R from hz)).1
  have hy := (max_lt_iff.mp (show max ‖z.1‖ ‖z.2‖ < R from hz)).2
  have nz : ‖(0 : E)‖ < R := by rwa [norm_zero]
  let F := fun x => f (x,z.2)
  have F0 : F 0 = 0 := (u 0 z.2 nz hy).2.2.2.1
  have d : DifferentiableOn ℂ F (_root_.Metric.ball 0 R) := by
    intro x a
    rw [mem_ball,dist_zero_right] at a
    exact ((u x z.2 a hy).1.comp (f := fun y => (y,z.2)) x (by fun_prop)).differentiableWithinAt
  have m : Set.MapsTo F (_root_.Metric.ball 0 R) (closedBall (F 0) ((‖z.2‖ / R)^2)) := by
    intro x a
    rw [mem_ball,dist_zero_right] at a
    rw [mem_closedBall,F0,dist_zero_right]
    apply double (g := fun y => f (x,y)) hr _ (u x 0 a nz).2.2.1 _ (by rwa [mem_ball,dist_zero_right])
    intro y b
    rw [mem_ball,dist_zero_right] at b
    have k := u x y a b
    exact ⟨k.1.comp (f := fun t => (x,t)) y (by fun_prop),k.2.1,k.2.2.2.2⟩
  have v := Complex.dist_le_div_mul_dist_of_mapsTo_ball d m
    (show z.1 ∈ _root_.Metric.ball 0 R by rwa [mem_ball,dist_zero_right])
  rw [F0,dist_zero_right,dist_zero_right] at v
  refine v.trans ?_
  have j : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have k : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  calc
    _ ≤ (‖z‖ / R)^2 / R * ‖z‖ := by gcongr
    _ = _ := by ring

theorem cubic (h : ∀ᶠ z : E × E in 𝓝 0, DifferentiableAt ℂ f z ∧
    f (z.1,0) = 0 ∧ f (0,z.2) = 0 ∧ f (z.1,-z.2) = f z) :
    Nonempty (Coleman.Dyadic.Cubic f) := by
  have k := h.self_of_nhds
  have a : ‖f 0‖ < 1 := by rw [show f 0 = 0 from k.2.1,norm_zero];exact zero_lt_one
  obtain ⟨R,hr,sub⟩ := _root_.Metric.mem_nhds_iff.mp
    (h.and (k.1.continuousAt.norm.eventually_lt continuousAt_const a))
  have e (z : E × E) (hz : ‖z‖ < R) := sub (show z ∈ _root_.Metric.ball 0 R by
    rwa [mem_ball,dist_zero_right])
  have l (z : E × E) (hz : ‖z‖ ≤ R/2) : ‖z‖ < R := hz.trans_lt (half_lt_self hr)
  exact ⟨⟨1 / R^3,R/2,half_pos hr,by positivity,
    fun z hz => bound hr (fun w hw => ⟨(e w hw).1.1,(e w hw).2.le,(e w hw).1.2⟩) z (l z hz),
    fun z hz => (e z (l z hz)).1.1⟩⟩

#print axioms bound
#print axioms cubic
end Coleman.ThirdOrder
end
