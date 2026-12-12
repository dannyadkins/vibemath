import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace Coleman.Logarithm
open Filter Topology
variable {n : ℕ} {Y : Type} [AddCommGroup Y] [TopologicalSpace Y]
local notation "E" => Fin n → ℝ

/-- Local coordinates near zero. The additive law is required only near zero. -/
structure Chart (n : ℕ) (Y : Type) [AddCommGroup Y] [TopologicalSpace Y] where
  e : OpenPartialHomeomorph (Fin n → ℝ) Y
  origin : 0 ∈ e.source
  zero : e 0 = 0
  r : ℝ
  pos : 0 < r
  local_add : ∀ x y, ‖x‖ < r → ‖y‖ < r → e (x+y) = e x + e y

def shrink (x : E) (j : ℕ) : E := (1/2 : ℝ)^j • x

theorem smaller (x : E) (j : ℕ) : ‖shrink x j‖ ≤ ‖x‖ := by
  rw [shrink,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem halved (x : E) (j : ℕ) : shrink x (j+1) + shrink x (j+1) = shrink x j := by
  rw [shrink,← add_smul,pow_succ,show (1/2 : ℝ)^j * (1/2) + (1/2 : ℝ)^j * (1/2) =
    (1/2 : ℝ)^j by ring]
  rfl

theorem small (x : E) {r : ℝ} (hr : 0 < r) : ∀ᶠ j in atTop, ‖shrink x j‖ < r := by
  have t : Tendsto (shrink x) atTop (𝓝 0) := by
    unfold shrink; simpa only [zero_smul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
        (by norm_num)).smul_const x
  exact t.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))

namespace Chart
variable (C : Chart n Y)

def approx (x : E) (j : ℕ) := (2^j : ℕ) • C.e (shrink x j)

theorem step (x : E) (j : ℕ) (h : ‖shrink x (j+1)‖ < C.r) :
    C.approx x (j+1) = C.approx x j := by
  rw [approx,approx,pow_succ,mul_smul,two_smul,← C.local_add _ _ h h,halved]

theorem stationary (x : E) : ∃ y, ∀ᶠ j in atTop, C.approx x j = y := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (small x C.pos)
  refine ⟨C.approx x m,eventually_atTop.2 ⟨m,?_⟩⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (C.step x j (hm (j+1) (by omega))).trans ih

def extend (x : E) := (C.stationary x).choose

theorem agrees {x : E} (hx : ‖x‖ < C.r) : C.extend x = C.e x := by
  obtain ⟨j,hj⟩ := (C.stationary x).choose_spec.exists
  refine hj.symm.trans ?_
  clear hj
  induction j with
  | zero => simp [approx,shrink]
  | succ j ih => exact (C.step x j ((smaller x _).trans_lt hx)).trans ih

def exp : (E) →+ Y where
  toFun := C.extend
  map_zero' := (C.agrees (by rw [norm_zero];exact C.pos)).trans C.zero
  map_add' x y := by
    obtain ⟨j,hxy,hx,hy,sx,sy⟩ := ((C.stationary (x+y)).choose_spec.and
      ((C.stationary x).choose_spec.and ((C.stationary y).choose_spec.and
        ((small x C.pos).and (small y C.pos))))).exists
    change (C.stationary (x+y)).choose = (C.stationary x).choose + (C.stationary y).choose
    rw [← hxy,← hx,← hy,approx,approx,approx,show shrink (x+y) j = shrink x j + shrink y j
      from smul_add _ _ _,C.local_add _ _ sx sy,smul_add]

theorem near : (C.exp : (E) → Y) =ᶠ[𝓝 0] C.e := by
  filter_upwards [Metric.ball_mem_nhds (0 : E) C.pos] with x hx
  exact C.agrees (by simpa [Metric.mem_ball] using hx)

theorem discrete : IsDiscrete (C.exp.ker : Set (E)) := by
  apply isDiscrete_iff_discreteTopology.mpr
  change DiscreteTopology C.exp.ker
  apply discreteTopology_of_isOpen_singleton_zero
  obtain ⟨u,hu,op,hz⟩ := mem_nhds_iff.mp (C.near.and (C.e.open_source.mem_nhds C.origin))
  have e : {0} = (Subtype.val : C.exp.ker → (E)) ⁻¹' u := by
    ext x
    constructor
    · rintro rfl
      exact hz
    intro hx
    obtain ⟨he,hs⟩ := hu hx
    apply Subtype.ext
    apply C.e.injOn hs C.origin
    exact he.symm.trans (x.property.trans C.zero.symm)
  rw [e]
  exact op.preimage continuous_subtype_val

variable [IsTopologicalAddGroup Y]

omit [IsTopologicalAddGroup Y] in
theorem map_nhds_zero : Filter.map C.exp (𝓝 0) = 𝓝 0 := by
  rw [Filter.map_congr C.near,C.e.map_nhds_eq C.origin,C.zero]

theorem openExp : IsOpenMap C.exp := by
  apply IsOpenMap.of_nhds_le
  intro x
  rw [← map_add_left_nhds_zero x,Filter.map_map,show C.exp ∘ (fun y => x+y) =
    (fun z => C.exp x + z) ∘ C.exp from funext fun y => map_add _ _ _,
    ← Filter.map_map,C.map_nhds_zero,map_add_left_nhds_zero]

theorem onto [PreconnectedSpace Y] : Function.Surjective C.exp := by
  have ho : IsOpen (C.exp.range : Set Y) := C.openExp.isOpen_range
  have h : IsClopen (C.exp.range : Set Y) := ⟨C.exp.range.isClosed_of_isOpen ho,ho⟩
  have he := h.eq_univ ⟨0,C.exp.range.zero_mem⟩
  exact fun y => show y ∈ (C.exp.range : Set Y) by rw [he]; trivial

theorem cover [PreconnectedSpace Y] : IsCoveringMap C.exp := by
  have cont : Continuous C.exp := continuous_of_continuousAt_zero C.exp (by
    rw [ContinuousAt,map_zero]
    exact C.map_nhds_zero.le)
  have q := C.openExp.isQuotientMap cont C.onto
  exact (q.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom C.discrete).isCoveringMap

#print axioms exp
#print axioms discrete
#print axioms onto
#print axioms cover
end Chart
end Coleman.Logarithm
end
