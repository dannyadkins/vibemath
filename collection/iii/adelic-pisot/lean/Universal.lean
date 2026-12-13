import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Algebraic pieces of universal specialization. The local descriptions of
inertia, height estimates, and the global Galois results remain informal. -/
namespace Uniformity.Universal

/-- If every conjugation on the finite geometric group can be realized
by the specialized subgroup, two conjugate evaluations recover a normally
generating set even when the constants are only virtually abelian. -/
theorem twoPlaces {G R : Type*} [Group G] [Group R]
    (θ : G →* R) (W E : Subgroup R) (S : Set R)
    (hE : E = Subgroup.normalClosure S)
    (action : ∀ g : R, ∃ w ∈ W, ∀ a ∈ E, g*a*g⁻¹ = w*a*w⁻¹)
    (evals : ∀ a ∈ S, ∃ σ τ : G,
        Commute (θ σ) (θ τ) ∧ a * θ τ ∈ W ∧ θ (σ * τ * σ⁻¹) ∈ W) :
    E ≤ W := by
  have hs : S ⊆ W := by
    intro a ha
    obtain ⟨σ,τ,hc,h₁,h₂⟩ := evals a ha
    rw [map_mul, map_mul, map_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at h₂
    change a ∈ W
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using W.mul_mem h₁ (W.inv_mem h₂)
  have hsE : S ⊆ E := by rw [hE]; exact Subgroup.subset_normalClosure
  rw [hE, Subgroup.normalClosure]
  intro a₀ ha₀
  refine Subgroup.closure_induction (fun x hx => ?_) (W.one_mem)
    (fun _ _ _ _ hx hy => W.mul_mem hx hy) (fun _ _ hx => W.inv_mem hx) ha₀
  obtain ⟨a,ha,hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
  obtain ⟨g,rfl⟩ := isConj_iff.mp hax
  obtain ⟨w,hw,hwg⟩ := action g
  rw [hwg a (hsE ha)]
  exact W.mul_mem (W.mul_mem hw (hs ha)) (W.inv_mem hw)

#print axioms twoPlaces
end Uniformity.Universal
