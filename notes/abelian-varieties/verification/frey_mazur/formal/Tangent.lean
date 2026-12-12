import frey_mazur.formal.Lie

set_option autoImplicit false
noncomputable section
namespace Coleman.Tangent
open Filter Topology Bump
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem differentiate {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y]
    (H : Quadratic.Estimate E Y)
    (lip : ∃ K, ∃ S ∈ 𝓝 (0 : E), LipschitzOnWith K H.e S)
    (u : Y →+ Y) (hu : Continuous u) (f : E → E) (hf : ContDiffAt ℝ 2 f 0) (hz : f 0 = 0)
    (acts : ∀ᶠ z in 𝓝 0, H.e (f z) = u (H.e z)) (x : E) :
    H.exp (fderiv ℝ f 0 x) = u (H.exp x) := by
  obtain ⟨K,S,hs,hk⟩ := lip
  obtain ⟨C,_,est⟩ := Differential.quadratic hf
  simp only [hz,sub_zero] at est
  let F := fderiv ℝ f 0
  let t := fun j : ℕ => (1/2 : ℝ)^j • x
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using p.smul_const x
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hz] using hf.continuousAt.tendsto
  have tg : Tendsto F (𝓝 0) (𝓝 0) := by simpa using F.continuous.tendsto 0
  have bd : ∀ᶠ j in atTop, dist (u (H.approx x j)) (H.approx (F x) j) ≤
      K * C * ‖x‖^2 * (1/2 : ℝ)^j := by
    filter_upwards [ht.eventually est,ht.eventually acts,(tf.comp ht) hs,(tg.comp ht) hs]
      with j h e a b
    let c := (1/2 : ℝ)^j
    have hc : 0 < c := by unfold c; positivity
    have h' : dist (f (t j)) (F (t j)) ≤ C * (c * ‖x‖)^2 := by
      rw [dist_eq_norm]
      change ‖f (c • x) - F (c • x)‖ ≤ C * ‖c • x‖^2 at h
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc] at h
      exact h
    have l := (hk.dist_le_mul (f (t j)) a (F (t j)) b).trans
      (mul_le_mul_of_nonneg_left h' K.coe_nonneg)
    rw [Quadratic.Estimate.approx,Quadratic.Estimate.approx,map_nsmul,
      ← map_smul F,← e,dist_eq_norm,← smul_sub]
    refine norm_nsmul_le.trans ?_
    rw [← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ((2^j : ℕ) : ℝ))).trans ?_
    have cancel : (2 : ℝ)^j * c = 1 := by unfold c; rw [← mul_pow];norm_num
    push_cast
    change (2 : ℝ)^j * (K * (C * (c * ‖x‖)^2)) ≤ K * C * ‖x‖^2 * c
    exact le_of_eq (by linear_combination (K : ℝ) * C * ‖x‖^2 * c * cancel)
  have b := p.const_mul ((K : ℝ) * C * ‖x‖^2)
  rw [mul_zero] at b
  apply tendsto_nhds_unique (H.limit (F x))
  exact ((hu.tendsto _).comp (H.limit x)).congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) bd b)

#print axioms differentiate

variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] {n : ℕ}

def localAction (e : OpenPartialHomeomorph E Y) (u : Y →+ Y) (x : E) :=
  e.symm (u (e x))

def Realizes (e : OpenPartialHomeomorph E Y) : Prop :=
  ∃ q : E →+ Y, IsCoveringMap q ∧ Function.Surjective q ∧
    ∀ u : Y →+ Y, Continuous u → ContDiffAt ℝ 2 (localAction e u) 0 →
      ∀ x, q (fderiv ℝ (localAction e u) 0 x) = u (q x)

theorem realize_metric {Y : Type} [NormedAddCommGroup Y] [CompactSpace Y] [PreconnectedSpace Y]
    (T : Differential.Frame (Fin n → ℝ) Y) : Realizes T.e := by
  obtain ⟨S,hs⟩ := Differential.prescribed T
  obtain ⟨H,hh⟩ := Taylor.prescribed S
  rw [hs] at hh
  refine ⟨H.exp,Inverse.cover H,Inverse.onto H,?_⟩
  intro u hu hf x
  apply differentiate H.toEstimate _ u hu _ hf _ _ x
  · rw [hh];exact T.lip
  · unfold localAction
    rw [T.zero,map_zero,← T.zero,T.e.left_inv T.origin]
  · have cont : Tendsto (fun z => u (T.e z)) (𝓝 0) (𝓝 (T.e 0)) := by
      have h : u (T.e 0) = T.e 0 := by simp [T.zero]
      exact h ▸ (hu.tendsto _).comp (T.e.continuousAt T.origin)
    filter_upwards [cont (T.e.open_target.mem_nhds (T.e.map_source T.origin))] with z hz
    rw [hh]
    exact T.e.right_inv hz

#print axioms realize_metric

theorem realize_normed {Y : Type} [AddCommGroup Y] [t : TopologicalSpace Y] [CompactSpace Y] [PreconnectedSpace Y]
    {n : ℕ} (U : Lie.Chart (Fin n → ℝ) Y) (G : AddGroupNorm Y)
    (good : G.toNormedAddCommGroup.toMetricSpace.toUniformSpace.toTopologicalSpace = t)
    (K : ℝ) (hk : 0 ≤ K) (S : Set (Fin n → ℝ)) (hs : S ∈ 𝓝 0) (src : S ⊆ U.e.source)
    (b : ∀ x ∈ S, ∀ y ∈ S, G (U.e x - U.e y) ≤ K^2 * dist x y ∧
        dist x y ≤ K * G (U.e x - U.e y)) : Realizes U.e := by
  subst t
  let _ := G.toNormedAddCommGroup
  refine realize_metric (Y := Y) ⟨U.e,U.o,U.zero,?_,?_,U.add⟩
  · refine ⟨⟨K^2,sq_nonneg _⟩,S,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    rw [dist_eq_norm (U.e x)]
    exact (b x hx y hy).1
  · have im : U.e '' S ∈ 𝓝 (0 : Y) := by
      have eq := U.e.map_nhds_eq U.o
      rw [U.zero] at eq
      rw [← eq]
      exact Filter.image_mem_map hs
    refine ⟨⟨K,hk⟩,U.e '' S,im,LipschitzOnWith.of_dist_le_mul ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [U.e.left_inv (src hx),U.e.left_inv (src hy),dist_eq_norm (U.e x)]
    exact (b x hx y hy).2

theorem realize {n : ℕ} [CompactSpace Y] [PreconnectedSpace Y] [IsTopologicalAddGroup Y]
    (U : Lie.Chart (Fin n → ℝ) Y) : Realizes U.e := by
  obtain ⟨r,hr,K,d⟩ := Lie.bounds U
  obtain ⟨S,hs,src,h⟩ := d.both
  exact realize_normed U _ (compatible _ d.cont) K d.nonneg S hs src h

theorem logarithm [CompactSpace Y] [PreconnectedSpace Y] [IsTopologicalAddGroup Y]
    (U : Lie.Chart (Fin n → ℝ) Y) : Nonempty (Logarithm.Chart n Y) := by
  obtain ⟨q,h,_,_⟩ := realize U
  obtain ⟨e,hz,he⟩ := h.isLocalHomeomorph 0
  exact ⟨⟨e,hz,by rw [← he,map_zero],1,one_pos,fun x y _ _ => by rw [← he,map_add]⟩⟩

#print axioms realize
#print axioms logarithm

local notation "V" => Fin n → ℝ

theorem lift (p : (V) →+ Y) (h : IsCoveringMap p) (f : (V) →+ Y) (hf : Continuous f) :
    ∃ F : Module.End ℝ (V), ∀ x, p (F x) = f x := by
  let m : C((V), Y) := ⟨f, hf⟩
  obtain ⟨F,⟨hz,he⟩,_⟩ := h.existsUnique_continuousMap_lifts m 0 0
    (by change p 0 = f 0;simp)
  have e (x : V) : p (F x) = f x := congrFun he x
  have hadd (x y : V) : F (x+y) = F x + F y := by
    have same : (fun z => F (x+z)) = (fun z => F x + F z) := by
      apply h.eq_of_comp_eq (F.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.add F.continuous) _ 0 (by simp [hz])
      funext z
      simp [e]
    exact congrFun same y
  let a : (V) →+ (V) := ⟨⟨F,hz⟩,hadd⟩
  exact ⟨(a.toRealLinearMap F.continuous).toLinearMap,e⟩

theorem unique {p : (V) →+ Y} (hp : IsCoveringMap p) (a b : Module.End ℝ (V))
    (h : ∀ x, p (a x) = p (b x)) (x : V) : a x = b x :=
  congrFun (hp.eq_of_comp_eq a.continuous_of_finiteDimensional
    b.continuous_of_finiteDimensional (funext h) 0 (by simp)) x

theorem coordinate {p q : (V) →+ Y} (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    ∃ D : (V) ≃ₗ[ℝ] (V), ∀ x, q (D x) = p x := by
  obtain ⟨F,hF⟩ := lift q hq p hp.continuous
  obtain ⟨G,hG⟩ := lift p hp q hq.continuous
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_,hF⟩
  · exact LinearMap.ext (unique hq _ _ (by intro x;simp [hF,hG]))
  · exact LinearMap.ext (unique hp _ _ (by intro x;simp [hF,hG]))

theorem conjugate {e : OpenPartialHomeomorph (V) Y} (he : Realizes e)
    {p : (V) →+ Y} (hp : IsCoveringMap p) :
    ∃ D : (V) ≃ₗ[ℝ] (V), ∀ u : Y →+ Y, Continuous u → ContDiffAt ℝ 2 (localAction e u) 0 →
      ∀ f : Module.End ℝ (V), (∀ x, p (f x) = u (p x)) →
      ∀ x, D (f x) = fderiv ℝ (localAction e u) 0 (D x) := by
  obtain ⟨q,hq,_,h⟩ := he
  obtain ⟨D,hD⟩ := coordinate hp hq
  refine ⟨D,?_⟩
  intro u hu h2 f hf
  apply unique hq (D.toLinearMap.comp f)
    ((fderiv ℝ (localAction e u) 0).toLinearMap.comp D.toLinearMap)
  intro x
  change q (D (f x)) = q (fderiv ℝ (localAction e u) 0 (D x))
  rw [hD,h u hu h2,hD,hf]

#print axioms coordinate
#print axioms conjugate
end Coleman.Tangent
end
