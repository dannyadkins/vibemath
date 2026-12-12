import frey_mazur.formal.Infinitesimal

set_option autoImplicit false
noncomputable section
namespace Coleman.Components
open TopologicalSpace Set Topology
variable {H X : Type} [AddCommGroup H] [TopologicalSpace X]
section
variable [TopologicalSpace H]

def shift (c : ∀ z : H, Continuous fun x => x + z) (z : H) : H ≃ₜ H where
  toFun x := x + z
  invFun x := x + -z
  left_inv _ := by simp
  right_inv _ := by simp
  continuous_toFun := c z
  continuous_invFun := c (-z)

abbrev Parts (H : Type) [TopologicalSpace H] := ↥(irreducibleComponents H)

def move (c : ∀ z : H, Continuous fun x => x + z) (z : H) (u : Parts H) : Parts H :=
  ⟨_,preimage_mem_irreducibleComponents u.2 (shift c z).isOpenEmbedding (by
    rw [(shift c z).surjective.range_eq,inter_univ]
    exact u.2.1.nonempty)⟩

theorem together [NoetherianSpace H]
    (c : ∀ z : H, Continuous fun x => x + z)
    (div : ∀ m : ℕ, 0 < m → ∀ y : H, ∃ x, m • x = y) :
    IsIrreducible (univ : Set H) := by
  have : Finite (Parts H) := finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let t : Parts H := ⟨_,irreducibleComponent_mem_irreducibleComponents (0 : H)⟩
  have zero : (0 : H) ∈ t.val := mem_irreducibleComponent
  suffices eq : t.val = univ from eq ▸ t.2.1
  apply eq_univ_of_forall
  intro y
  obtain ⟨z,rfl⟩ := div (Nat.card (Equiv.Perm (Parts H))) Nat.card_pos y
  let g : Equiv.Perm (Parts H) := {
    toFun := move c z
    invFun := move c (-z)
    left_inv := fun a => Subtype.ext (by
      ext x
      change x + -z + z ∈ a.val ↔ x ∈ a.val
      simp)
    right_inv := fun a => Subtype.ext (by
      ext x
      change x + z + -z ∈ a.val ↔ x ∈ a.val
      simp) }
  have e (n : ℕ) (x : H) : x ∈ ((g ^ n) t).val ↔ x + n • z ∈ t.val := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      change x + z ∈ ((g ^ n) t).val ↔ _
      rw [ih,succ_nsmul,add_assoc,add_comm z]
  have k := e (Nat.card (Equiv.Perm (Parts H))) 0
  rw [pow_card_eq_one',Equiv.Perm.one_apply,zero_add] at k
  exact k.mp zero
end

#print axioms together
theorem image [NoetherianSpace X] (f : H → X)
    (cont : ∀ z : H, ∃ g : X → X, Continuous g ∧ ∀ x, g (f x) = f (x + z))
    (div : ∀ m : ℕ, 0 < m → ∀ y : H, ∃ x, m • x = y) :
    IsIrreducible (closure (Set.range f)) := by
  let _ := TopologicalSpace.induced f ‹_›
  have ind : IsInducing f := IsInducing.induced f
  have := ind.noetherianSpace
  have c (z : H) : Continuous fun x => x + z := by
    obtain ⟨g,hg,e⟩ := cont z
    apply ind.continuous_iff.mpr
    rw [show f ∘ (fun x => x + z) = g ∘ f from funext fun x => (e x).symm]
    exact hg.comp ind.continuous
  rw [← Set.image_univ]
  exact ((together c div).image f ind.continuous.continuousOn).closure

#print axioms image
end Coleman.Components
end
