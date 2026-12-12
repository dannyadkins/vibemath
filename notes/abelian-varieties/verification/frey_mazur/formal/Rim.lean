import frey_mazur.formal.Nodes

set_option autoImplicit false
noncomputable section
namespace Coleman.Rim
open Filter Topology Metric Set

theorem uniform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set Y}
    (hs : IsCompact s) (x : X) (P : ℝ → X → Y → Prop)
    (mono : ∀ c d, c ≤ d → ∀ x y, P c x y → P d x y)
    (h : ∀ t ∈ s, ∃ c, ∀ᶠ p : X × Y in 𝓝 (x,t), P c p.1 p.2) :
    ∃ c, 1 ≤ c ∧ ∀ᶠ z in 𝓝 x, ∀ t ∈ s, P c z t := by
  refine hs.induction_on (p := fun s => ∃ c, 1 ≤ c ∧ ∀ᶠ z in 𝓝 x, ∀ t ∈ s, P c z t)
    ⟨1,le_rfl,Eventually.of_forall (by simp)⟩ ?_ ?_ ?_
  · rintro a b le ⟨c,hc,hb⟩
    exact ⟨c,hc,hb.mono fun z hz t ht => hz t (le ht)⟩
  · rintro a b ⟨c,hc,ha⟩ ⟨d,_,hb⟩
    refine ⟨max c d,hc.trans (le_max_left _ _),?_⟩
    filter_upwards [ha,hb] with z hz hw
    rintro t (ht|ht)
    · exact mono _ _ (le_max_left _ _) _ _ (hz t ht)
    · exact mono _ _ (le_max_right _ _) _ _ (hw t ht)
  intro t ht
  obtain ⟨c,hc⟩ := h t ht
  obtain ⟨u,hu,v,hv,sub⟩ := mem_nhds_prod_iff.mp hc
  refine ⟨v,mem_nhdsWithin_of_mem_nhds hv,max 1 c,le_max_left _ _,?_⟩
  filter_upwards [hu] with z hz
  exact fun t ht => mono _ _ (le_max_right _ _) _ _ (sub (show (z,t) ∈ u ×ˢ v from ⟨hz,ht⟩))

theorem global {Y : Type} [TopologicalSpace Y] {s : Set Y} (hs : IsCompact s)
    (P : ℝ → Y → Prop) (mono : ∀ c d, c ≤ d → ∀ y, P c y → P d y)
    (h : ∀ t ∈ s, ∃ c, ∀ᶠ p in 𝓝 t, P c p) :
    ∃ c, 1 ≤ c ∧ ∀ t ∈ s, P c t := by
  obtain ⟨c,hc,e⟩ := uniform hs () (fun c _ t => P c t)
    (fun c d le _ => mono c d le) (by
      intro t ht
      obtain ⟨c,a⟩ := h t ht
      exact ⟨c,continuous_snd.continuousAt.eventually a⟩)
  exact ⟨c,hc,e.self_of_nhds⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {U : Set E} {a b : E → ℂ}

def line (v y : E) (t : ℂ) := y + t • v

theorem find (u : U ∈ 𝓝 x)
    (dif : ∀ y ∈ U, DifferentiableAt ℂ b y)
    (nz : ∃ᶠ y in 𝓝 x, b y ≠ 0) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ closedBall (0 : ℂ) r, line v x t ∈ U) ∧
      ∀ t ∈ sphere (0 : ℂ) r, b (line v x t) ≠ 0 := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp u
  obtain ⟨z,hz,bz⟩ := (nz.and_eventually (ball_mem_nhds x (half_pos he))).exists
  let v := z - x
  have hv : ‖v‖ < ε / 2 := by rw [show v = z - x from rfl,← dist_eq_norm];exact bz
  have inside (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : line v x t ∈ U := by
    apply sub
    rw [mem_ball,line,dist_eq_norm,add_sub_cancel_left,norm_smul]
    rw [mem_ball,dist_zero_right] at ht
    exact (mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)).trans_lt (by linarith)
  have h : AnalyticOnNhd ℂ (b ∘ line v x) (ball (0 : ℂ) 2) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro t ht
    exact ((dif _ (inside _ ht)).comp t (by unfold line;fun_prop)).differentiableWithinAt
  have o : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self (by norm_num)
  have isolated := (h 0 o).eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro e
    have w := h.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 2).isPreconnected o e
    apply hz
    simpa [line,v] using w (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))
  obtain ⟨δ,hd,small⟩ := Metric.mem_nhdsWithin_iff.mp isolated
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd (by norm_num : (0 : ℝ) < 2))
  refine ⟨v,r,hr,fun t ht => inside _ (closedBall_subset_ball (lt_min_iff.mp hr').2 ht),?_⟩
  intro t ht
  rw [mem_sphere] at ht
  exact small ⟨Metric.mem_ball.mpr (ht.trans_lt (lt_min_iff.mp hr').1),
    show t ≠ 0 from dist_pos.mp (ht.symm ▸ hr)⟩

#print axioms uniform
#print axioms global
#print axioms find

theorem compare (u : IsOpen U) (hx : x ∈ U)
    (da : ∀ y ∈ U, ContinuousAt a y)
    (db : ∀ y ∈ U, DifferentiableAt ℂ b y)
    (nz : ∃ᶠ y in 𝓝 x, b y ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ (s : E → ℂ) (M : ℝ),
      (∀ z ∈ U, DifferentiableAt ℂ s z) →
      (∀ z ∈ U, ‖a z‖ < C * ‖b z‖ → ‖s z‖ ≤ M) → ‖s y‖ ≤ M := by
  obtain ⟨v,r,hr,disc,edge⟩ := find (u.mem_nhds hx) db nz
  have cont : Continuous (fun p : E × ℂ => line v p.1 p.2) := by unfold line;fun_prop
  obtain ⟨_,_,near⟩ := uniform (isCompact_closedBall (0 : ℂ) r) x
    (fun _ y t => line v y t ∈ U) (fun _ _ _ _ _ h => h)
    (fun t ht => ⟨1,cont.continuousAt.eventually (u.mem_nhds (disc t ht))⟩)
  obtain ⟨C,hC,good⟩ := uniform (isCompact_sphere (0 : ℂ) r) x
    (fun c y t => ‖a (line v y t)‖ < c * ‖b (line v y t)‖)
    (fun _ _ le _ _ h => h.trans_le (mul_le_mul_of_nonneg_right le (norm_nonneg _))) (by
      intro t ht
      have hm := disc t (sphere_subset_closedBall ht)
      have hp := norm_pos_iff.mpr (edge t ht)
      obtain ⟨c,hc⟩ := exists_gt (‖a (line v x t)‖ / ‖b (line v x t)‖)
      exact ⟨c,((da _ hm).comp (f := fun p : E × ℂ => line v p.1 p.2) (x := (x,t)) cont.continuousAt).norm.eventually_lt
        (continuousAt_const.mul ((db _ hm).continuousAt.comp (f := fun p : E × ℂ => line v p.1 p.2) (x := (x,t)) cont.continuousAt).norm)
        ((div_lt_iff₀ hp).mp hc)⟩)
  refine ⟨C,hC,?_⟩
  filter_upwards [near,good] with y hy gy
  intro s M ds bound
  have hd : DifferentiableOn ℂ (s ∘ line v y) (closure (ball (0 : ℂ) r)) := by
    intro t ht
    exact ((ds _ (hy t (closure_ball_subset_closedBall ht))).comp t
      (by unfold line;fun_prop)).differentiableWithinAt
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
    (C := M) (by
      intro t ht
      rw [frontier_ball _ hr.ne'] at ht
      exact bound _ (hy _ (sphere_subset_closedBall ht)) (gy _ ht))
    (subset_closure (mem_ball_self hr))
  simpa [line] using h

#print axioms compare
end Coleman.Rim
end
