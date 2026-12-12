import frey_mazur.formal.Overlap

set_option autoImplicit false
noncomputable section
namespace Coleman.Peak
open Grid Sampling Fractions Windows Overlap Filter Topology Metric Set
variable {g d b : ℕ} {Y : Type} [TopologicalSpace Y] {p : V g → Y}
    {U : Set Y} {w : Fin (g+1) → Y → ℂ}

def sections (D : Fin b → Window p U w) (d : ℕ) : Sections g b d where
  toFun a i z := (D i).F.cleared a (p ((D i).L z))
  map_add' := by
    intro a b
    funext i z
    simp [Local.cleared,Fractions.eval,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' := by
    intro c a
    funext i z
    simp [Local.cleared,Fractions.eval,mul_assoc,Finset.mul_sum,mul_left_comm]

theorem diff (hp : Continuous p) (D : Fin b → Window p U w)
    (a : Coeff g d) (i : Fin b) (z : V g) (hz : ‖z‖ ≤ 4) :
    DifferentiableAt ℂ (sections D d a i) z :=
  (smooth (D i).F a hp _ ((D i).maps z hz)).comp z ((D i).dif z)

theorem occurs (hp : Continuous p) (D : Fin b → Window p U w)
    (cov : ∀ y, ∃ i, y ∈ (D i).core) (a : Coeff g d)
    (y : Y) (h : ∀ j, ContinuousAt (w j) y) (ne : Fractions.eval a w y ≠ 0) :
    ∃ i z, ‖z‖ ≤ 1 ∧ 0 < ‖sections D d a i z‖ := by
  obtain ⟨i,hi⟩ := cov y
  obtain ⟨x,hx,rfl⟩ := hi
  rw [mem_ball,dist_zero_right] at hx
  have r := (D i).F.freq _ ((D i).maps x (hx.le.trans (by norm_num)))
  have o : (D i).core ∈ 𝓝 (p ((D i).L x)) :=
    (D i).inner.mem_nhds ⟨x,by rwa [mem_ball,dist_zero_right],rfl⟩
  obtain ⟨z,hz,h₁,h₂⟩ := (r.and_eventually (hp.continuousAt.eventually
    ((show ∀ᶠ u in 𝓝 (p ((D i).L x)), u ∈ (D i).core from o).and ((Fractions.cont a h).eventually_ne ne)))).exists
  obtain ⟨t,ht,e⟩ := h₁
  rw [mem_ball,dist_zero_right] at ht
  refine ⟨i,t,ht.le,norm_pos_iff.mpr ?_⟩
  change (D i).F.cleared a ((p ∘ (D i).L) t) ≠ 0
  rw [e,Local.cleared]
  exact mul_ne_zero (pow_ne_zero _ hz) h₂

theorem max (hp : Continuous p) (D : Fin b → Window p U w)
    (a : Coeff g d) (nonzero : ∃ i z, ‖z‖ ≤ 1 ∧ 0 < ‖sections D d a i z‖) :
    ∃ M : ℝ, 0 < M ∧ Small D a M ∧ ∃ i z, ‖z‖ ≤ 1 ∧ M ≤ ‖sections D d a i z‖ := by
  let S := ⋃ i, (fun z => ‖sections D d a i z‖) '' closedBall (0 : V g) 1
  have k : IsCompact S := by
    apply isCompact_iUnion
    intro i
    apply (isCompact_closedBall _ _).image_of_continuousOn
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (diff hp D a i z (hz.trans (by norm_num))).continuousAt.norm.continuousWithinAt
  obtain ⟨i,z,hz,hn⟩ := nonzero
  have m : ‖sections D d a i z‖ ∈ S :=
    mem_iUnion.mpr ⟨i,z,by rwa [mem_closedBall,dist_zero_right],rfl⟩
  obtain ⟨M,hm,hmax⟩ := k.exists_isMaxOn ⟨_,m⟩ continuousOn_id
  obtain ⟨j,x,hx,rfl⟩ := mem_iUnion.mp hm
  refine ⟨_,hn.trans_le (hmax m),?_,j,x,by rwa [mem_closedBall,dist_zero_right] at hx,le_rfl⟩
  rintro j _ ⟨x,hx,rfl⟩
  exact hmax (mem_iUnion.mpr ⟨j,x,ball_subset_closedBall hx,rfl⟩)

#print axioms sections
#print axioms diff
#print axioms occurs
#print axioms max

theorem dependence [CompactSpace Y]
    (hp : Continuous p) (op : IsOpenMap p) (onto : Function.Surjective p)
    (hw : ∀ y ∈ U, ∀ j, ContinuousAt (w j) y)
    (loc : ∀ y : Y, ∃ F : Local p U w, y ∈ F.W) :
    Dependent g U w := by
  by_contra no
  obtain ⟨b,D,cov⟩ := Windows.finite hp op onto loc
  obtain ⟨C,hC,upper⟩ := Overlap.all hp D cov
  apply Sampling.impossible hC (fun d _ => sections D d)
  intro d hd a ha
  obtain ⟨y,hy,ney⟩ : ∃ y ∈ U, Fractions.eval a w y ≠ 0 := by
    by_contra! h
    exact no ⟨d,hd,a,ha,h⟩
  obtain ⟨M,hm,sm,peak⟩ := max hp D a (occurs hp D cov a y (hw y hy) ney)
  exact ⟨M,hm,fun i z hz => ⟨diff hp D a i z hz,(upper i z hz).2 d a M hm sm⟩,peak⟩

#print axioms dependence
end Coleman.Peak
end
