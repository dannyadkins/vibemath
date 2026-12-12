import frey_mazur.formal.Quadratic
import frey_mazur.formal.Logarithm

set_option autoImplicit false
noncomputable section
namespace Coleman.Inverse
open Filter Topology _root_.Metric Quadratic
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]

structure Local (E Y : Type) [NormedAddCommGroup E] [NormedAddCommGroup Y]
    extends Estimate E Y where
  lower : ∀ᶠ x in 𝓝 0, ‖x‖ ≤ C * ‖e x‖
  onto : ∀ S ∈ 𝓝 (0 : E), e '' S ∈ 𝓝 (0 : Y)

variable [CompleteSpace Y] (H : Local E Y)

theorem nearby : ∀ᶠ x in 𝓝 (0 : E),
    (‖x‖ ≤ H.C * ‖H.e x‖ ∧ dist (H.e x) (H.exp x) ≤ ‖H.e x‖ / 2) ∧
      ‖x‖ ≤ 2 * H.C * ‖H.exp x‖ := by
  have b : ∀ᶠ x in 𝓝 (0 : E), 4 * H.C * H.C * ‖x‖ < 1 := by
    have t : Continuous (fun x : E => 4 * H.C * H.C * ‖x‖) := by fun_prop
    exact (t.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [H.lower,b] with x hx h
  have cp := H.pos
  have d : dist (H.e x) (H.exp x) ≤ ‖H.e x‖ / 2 := by
    refine (H.close x).trans ?_
    apply le_of_mul_le_mul_left _ cp
    nlinarith only [mul_le_mul_of_nonneg_right h.le (norm_nonneg x),hx]
  refine ⟨⟨hx,d⟩,hx.trans ?_⟩
  have w : ‖H.e x‖ ≤ 2 * ‖H.exp x‖ := by
    have t := dist_triangle (H.e x) (H.exp x) 0
    rw [dist_zero_right,dist_zero_right] at t
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left w cp.le]

theorem discrete : IsDiscrete (H.exp.ker : Set E) := by
  apply isDiscrete_iff_discreteTopology.mpr
  change DiscreteTopology H.exp.ker
  apply discreteTopology_of_isOpen_singleton_zero
  obtain ⟨u,hu,op,hz⟩ := _root_.mem_nhds_iff.mp (nearby H)
  have e : {0} = (Subtype.val : H.exp.ker → E) ⁻¹' u := by
    ext x
    constructor
    · rintro rfl
      exact hz
    intro hx
    apply Subtype.ext
    have lb := (hu hx).2
    rw [show H.exp x.val = 0 from x.property,norm_zero,mul_zero] at lb
    exact norm_le_zero_iff.mp lb
  rw [e]
  exact op.preimage continuous_subtype_val

variable [ProperSpace E]

theorem local_image (S : Set E) (s : S ∈ 𝓝 (0 : E)) : H.exp '' S ∈ 𝓝 (0 : Y) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem s (nearby H))
  let R := r/2
  have hR : 0 < R := half_pos hr
  have small : closedBall 0 R ⊆ _root_.Metric.ball (0 : E) r :=
    closedBall_subset_ball (half_lt_self hr)
  let B := closedBall (0 : E) R
  have near : H.e '' B ∈ 𝓝 (0 : Y) := H.onto B (closedBall_mem_nhds _ hR)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp near
  have cp := H.pos
  have tiny : ∀ᶠ y in 𝓝 (0 : Y), 5 * H.C * ‖y‖ < R := by
    have t : Continuous (fun y : Y => 5 * H.C * ‖y‖) := by fun_prop
    exact (t.tendsto 0).eventually (gt_mem_nhds (by simpa using hR))
  filter_upwards [tiny,ball_mem_nhds (0 : Y) hε] with y hy hεy
  have compact : IsCompact B := isCompact_closedBall _ _
  have hz : 0 ∈ B := mem_closedBall_self hR.le
  have cont : Continuous (fun x => dist (H.exp x) y) := H.continuous.dist continuous_const
  obtain ⟨x,hx,hbest⟩ := compact.exists_isMinOn ⟨0,hz⟩ cont.continuousOn
  refine ⟨x,(hs (small hx)).1,?_⟩
  by_contra nx
  have d : dist (H.exp x) y ≤ ‖y‖ := by
    simpa using (show dist (H.exp x) y ≤ dist (H.exp 0) y from hbest hz)
  have hxp : ‖H.exp x‖ ≤ 2 * ‖y‖ := by
    have t := dist_triangle (H.exp x) y 0
    rw [dist_zero_right,dist_zero_right] at t
    linarith
  have we : ‖y - H.exp x‖ = dist (H.exp x) y := by rw [← dist_eq_norm,dist_comm]
  have hb : y - H.exp x ∈ _root_.Metric.ball (0 : Y) ε := by
    rw [mem_ball,dist_zero_right,we]
    exact d.trans_lt (by simpa [mem_ball] using hεy)
  obtain ⟨v,hv,ev⟩ := he hb
  have bv := (hs (small hv)).2.1
  rw [ev,we] at bv
  have bx := (hs (small hx)).2.2
  have ok : x + v ∈ B := by
    rw [show B = closedBall (0 : E) R from rfl,mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    nlinarith only [bx,bv.1,hy,mul_le_mul_of_nonneg_left d cp.le,
      mul_le_mul_of_nonneg_left hxp cp.le]
  have lo : dist (H.exp x) y ≤ dist (H.exp (x+v)) y := hbest ok
  have eq : dist (H.exp (x+v)) y = dist (y-H.exp x) (H.exp v) := by
    rw [map_add,dist_comm,dist_eq_norm,dist_eq_norm,sub_sub,add_comm (H.exp x)]
  rw [eq] at lo
  linarith [bv.2, dist_pos.mpr nx]

theorem open_exp : IsOpenMap H.exp := by
  have ho : 𝓝 (0 : Y) ≤ Filter.map H.exp (𝓝 (0 : E)) := by
    intro s hs
    exact Filter.mem_of_superset (local_image H _ (Filter.mem_map.mp hs))
      (Set.image_preimage_subset _ _)
  apply IsOpenMap.of_nhds_le
  intro x
  rw [← map_add_left_nhds_zero x,Filter.map_map,
    show H.exp ∘ (fun y => x+y) = (fun z => H.exp x + z) ∘ H.exp from
      funext fun y => map_add _ _ _,← Filter.map_map]
  exact (map_add_left_nhds_zero (H.exp x)).symm.le.trans (Filter.map_mono ho)

variable [PreconnectedSpace Y]

theorem onto : Function.Surjective H.exp := by
  have op : IsOpen (H.exp.range : Set Y) := (open_exp H).isOpen_range
  have h : IsClopen (H.exp.range : Set Y) := ⟨H.exp.range.isClosed_of_isOpen op,op⟩
  have he := h.eq_univ ⟨0,H.exp.range.zero_mem⟩
  exact fun y => show y ∈ (H.exp.range : Set Y) by rw [he]; trivial

theorem cover : IsCoveringMap H.exp := by
  have q := (open_exp H).isQuotientMap H.continuous (onto H)
  exact (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (discrete H)).isCoveringMap

theorem chart {n : ℕ} (T : Local (Fin n → ℝ) Y) : Nonempty (Logarithm.Chart n Y) := by
  obtain ⟨e,hz,he⟩ := (cover T).isLocalHomeomorph 0
  exact ⟨⟨e,hz,by rw [← he,map_zero],1,one_pos,fun x y _ _ => by rw [← he,map_add]⟩⟩

#print axioms nearby
#print axioms discrete
#print axioms local_image
#print axioms open_exp
#print axioms cover
#print axioms chart
end Coleman.Inverse
end
