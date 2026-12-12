import frey_mazur.formal.Reading

set_option autoImplicit false
noncomputable section
namespace Coleman.Continuation
open AlgebraicGeometry CategoryTheory AV.ExtensionPoints Filter Topology Set _root_.Metric Reading
open scoped CategoryTheory.MonObj CategoryTheory.GrpObj
attribute [local instance] Strong.space Points.top
variable {K : Type} [Field K] [CharZero K] [Algebra (AlgebraicClosure K) ℂ]
    {A B : AV K} (Q : GraphMap.Map A B)
    {U : Set B.geometric.G.X.left}

theorem propagate (op : IsOpen U) (l : ℂ → Holomorphic.V A) (hl : Differentiable ℂ l) :
    IsClopen (interior {t | Reading.image Q (l t) ∉ U}) := by
  refine ⟨isClosed_of_closure_subset ?_,isOpen_interior⟩
  intro t ht
  obtain ⟨R,v,hv,hm,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show Reading.image Q (l t) ∈ (⊤ : B.geometric.G.X.left.Opens) from trivial)
  obtain ⟨r,hr,inside⟩ := _root_.Metric.mem_nhds_iff.mp
    (((IsOpenImmersion.isOpen_range v).preimage ((cont Q).comp hl.continuous)).mem_nhds
      (x := t) hm)
  obtain ⟨s,hs,hs'⟩ := mem_closure_iff.mp ht (_root_.Metric.ball t r) isOpen_ball (mem_ball_self hr)
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (ball_mem_nhds t hr)
  intro z hz
  change Reading.image Q (l z) ∉ U
  intro uz
  obtain ⟨a,ha,sub⟩ := refineOpen v op (inside hz) uz
  have h : AnalyticOnNhd ℂ (coord Q v a ∘ l) (_root_.Metric.ball t r) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun y hy => ((dif Q v a _ (inside hy)).comp y (hl y)).differentiableWithinAt
  have vanish : (coord Q v a ∘ l) =ᶠ[𝓝 s] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hs,mem_interior_iff_mem_nhds.mp hs'] with y hy miss
    change coord Q v a (l y) = 0
    by_contra nz
    exact miss (sub ((hit Q v a (l y)).mpr ⟨inside hy,nz⟩))
  exact ((hit Q v a (l z)).mp ha).2
    (h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball t r).isPreconnected hs vanish hz)

theorem frequent (op : IsOpen U) {y : Holomorphic.V A} (hy : Reading.image Q y ∈ U)
    (x : Holomorphic.V A) : ∃ᶠ z in 𝓝 x, Reading.image Q z ∈ U := by
  intro h
  let l := fun t : ℂ => x + t • (y - x)
  have d : Differentiable ℂ l := by unfold l;fun_prop
  have a : l 0 = x := by simp [l]
  have b : l 1 = y := by simp [l]
  have o : (0 : ℂ) ∈ interior {t | Reading.image Q (l t) ∉ U} := by
    apply mem_interior_iff_mem_nhds.mpr
    exact (d.continuous.tendsto 0).eventually (by rw [a]; exact h)
  have e := (propagate Q op l d).eq_univ ⟨0,o⟩
  have k := interior_subset (show (1 : ℂ) ∈ interior {t | Reading.image Q (l t) ∉ U}
    by rw [e];trivial)
  exact k (by rw [b];exact hy)

#print axioms propagate
#print axioms frequent
end Coleman.Continuation
end
