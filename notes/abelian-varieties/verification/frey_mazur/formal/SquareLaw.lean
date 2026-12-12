import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import frey_mazur.formal.ThirdOrder
import frey_mazur.formal.LiftCoords


set_option autoImplicit false
noncomputable section
namespace Coleman.SquareLaw
open Filter Topology Duplication LiftCoords
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type} [AddCommGroup Y] {p : E →+ Y} {b : Y → Y → ℂ}

structure Law (p : E →+ Y) (b : Y → Y → ℂ) : Prop where
  nz : ∀ x y, b x y ≠ 0
  atZero : b 0 0 = 1
  compat : ∀ x y, b (x+x) (y+y) * b x x ^ 2 * b y y ^ 2 =
    b (x+y) (x+y) * b (x-y) (x-y) * b x y ^ 4
  localLaw : ∀ᶠ z : E × E in 𝓝 0,
    DifferentiableAt ℂ (fun w : E × E => b (p w.1) (p w.2)) z ∧
      b (p z.1) 0 = 1 ∧ b 0 (p z.2) = 1 ∧ b (p z.1) (-p z.2) = b (p z.1) (p z.2)

theorem estimate (h : Law p b) :
    Nonempty (Coleman.Dyadic.Cubic (logs (pull p b))) := by
  let f := fun w : E × E => b (p w.1) (p w.2)
  have e : f 0 = 1 := by simp [f,h.atZero]
  have c : ContinuousAt f 0 := h.localLaw.self_of_nhds.1.continuousAt
  have m : ∀ᶠ z in 𝓝 (0 : E × E), f z ∈ Complex.slitPlane :=
    c.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [e];exact Complex.one_mem_slitPlane))
  apply ThirdOrder.cubic
  filter_upwards [h.localLaw,m] with z hz hm
  refine ⟨hz.1.clog hm,?_,?_,?_⟩
  · simp [logs,pull,hz.2.1]
  · simp [logs,pull,hz.2.2.1]
  · simp [logs,pull,hz.2.2.2]

def system (h : Law p b) : System (pull p b) where
  nz x y := h.nz _ _
  compatibility x y := by simp only [pull,map_add,map_sub,h.compat]
  small := (estimate h).some

theorem seed [TopologicalSpace Y] (hp : IsCoveringMap p) (h : Law p b)
    (A : Atlas p b) : Nonempty (Multiplier.Seed p b) :=
  LiftCoords.seed hp A (system h) h.atZero

#print axioms estimate
#print axioms system
#print axioms seed
end Coleman.SquareLaw
end
