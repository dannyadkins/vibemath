import frey_mazur.formal.Differential
import frey_mazur.formal.Bump

set_option autoImplicit false
noncomputable section
namespace Coleman.Lie
open Filter Topology Bump _root_.Metric
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Y] [TopologicalSpace Y]

structure Chart (E Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup Y] [TopologicalSpace Y] where
  e : OpenPartialHomeomorph E Y
  o : 0 ∈ e.source
  zero : e 0 = 0
  add : ContDiffAt ℝ 2 (fun z : E × E => e.symm (e z.1 + e z.2)) 0
  sub : ContDiffAt ℝ 1 (fun z : E × E => e.symm (e z.1 - e z.2)) 0

theorem bounds [IsTopologicalAddGroup Y] (U : Chart E Y) :
    ∃ (r : ℝ) (hr : 0 < r) (K : ℝ), (Patch.mk U.e U.o U.zero r hr).Bounds K := by
  obtain ⟨K,S,hs,hk⟩ := U.sub.exists_lipschitzOnWith
  have f : Tendsto (fun z : E × E => U.e z.1) (𝓝 0) (𝓝 (U.e 0)) :=
    (U.e.continuousAt U.o).tendsto.comp (continuous_fst.tendsto (0 : E × E))
  have g : Tendsto (fun z : E × E => U.e z.2) (𝓝 0) (𝓝 (U.e 0)) :=
    (U.e.continuousAt U.o).tendsto.comp (continuous_snd.tendsto (0 : E × E))
  have sum : Tendsto (fun z : E × E => U.e z.1 - U.e z.2) (𝓝 0) (𝓝 (U.e 0)) :=
    (show U.e 0 - U.e 0 = U.e 0 by simp [U.zero]) ▸ f.sub g
  have target : ∀ᶠ z : E × E in 𝓝 0, U.e z.1 - U.e z.2 ∈ U.e.target :=
    sum.eventually (U.e.open_target.mem_nhds (U.e.map_source U.o))
  have source : ∀ᶠ z : E × E in 𝓝 0, z.1 ∈ U.e.source :=
    (continuous_fst.tendsto _).eventually (U.e.open_source.mem_nhds U.o)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (target.and source))
  have sub {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : (x,y) ∈ _root_.Metric.ball (0 : E × E) r := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hx hy
  refine ⟨r,hr,K,K.coe_nonneg,fun x hx => (h (sub hx hx)).2.2,
    fun x y hx hy => (h (sub hx hy)).2.1,?_⟩
  intro x y z hx hy hz
  have e := hk.dist_le_mul (x,y) (h (sub hx hy)).1 (x,z) (h (sub hx hz)).1
  rw [show dist (x,y) (x,z) = dist y z by simp [Prod.dist_eq]] at e
  exact e

#print axioms bounds

end Coleman.Lie
end
