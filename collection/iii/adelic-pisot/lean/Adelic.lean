import LocalLift
import Independence
import Frobenius
import Mathlib.Topology.Basic

/-! Conditional group conclusion for the specialization theorem.
Block zero contains all exceptional primes simultaneously. A positive
index denotes one other prime, with all positive depths retained. -/
namespace SmallPoints
open Function
universe u
variable {Γ R : Type*} [Group Γ] [TopologicalSpace Γ] [Group R]

structure Blocks (H F : Subgroup Γ) (π : Γ →* R) where
  B : ℕ → ℕ → Type u
  [group : ∀ n i, Group (B n i)]
  [fin : ∀ n i, Finite (B n i)]
  f : ∀ n i, π.ker →* B n i
  derived : ⁅F,F⁆ ≤ π.ker
  basis : ∀ g : π.ker, ∀ V : Set Γ, IsOpen V → g.val ∈ V →
    ∃ (n : ℕ) (s : Finset ℕ), ∀ h : π.ker,
      (∀ i ∈ s, f n i h = f n i g) → h.val ∈ V
  cutoff : ℕ
  fixed : ∀ n, projects H π (f n 0)
  moving : ∀ n i, 0 < i → i ≤ cutoff → Level.{u} H F π (f n i)
  large : ∀ n i, cutoff < i → projects H π (f n i)
  sep : ∀ n i j, i ≠ 0 → i ≠ j → Separated (B n i) (B n j)
  perfect : ∀ n i, i ≠ 0 →
    ⁅(⊤ : Subgroup (B n i)),(⊤ : Subgroup (B n i))⁆ = ⊤

attribute [instance] Blocks.group Blocks.fin

theorem kernel {H F : Subgroup Γ} {π : Γ →* R}
    (closed : IsClosed (H : Set Γ)) (d : Blocks H F π) : π.ker ≤ H := by
  intro x hx
  by_contra out
  obtain ⟨n,s,localTest⟩ := d.basis ⟨x,hx⟩ _ closed.isOpen_compl out
  have onto : ∀ i, projects H π (d.f n i) := by
    intro i
    by_cases zero : i = 0
    · subst i;exact d.fixed n
    rcases le_or_gt i d.cutoff with h|h
    · exact projects_of_level H F π _ d.derived (d.moving n i (Nat.pos_of_ne_zero zero) h)
    · exact d.large n i h
  obtain ⟨g,hg⟩ := simultaneous (fun i => (d.f n i).comp (inside H π).subtype)
    onto (d.sep n) (d.perfect n) (fun i => d.f n i ⟨x,hx⟩) s
  exact localTest g.val hg g.property

variable {G X A : Type*} [Group G] [MulAction G X] [Group A] [Fintype X] [Fintype A]

theorem fullImage (two : double G X) (q : G →* A)
    (large : Fintype.card A < Fintype.card X - 1) {x y : X} (xy : x ≠ y)
    (θ : G →* R) (ab : ∀ g h, q g = 1 → q h = 1 → Commute (θ g) (θ h))
    (H : Subgroup Γ) (π : Γ →* R) (F : Subgroup Γ)
    (closed : IsClosed (H : Set Γ)) (d : Blocks H F π)
    (E : Subgroup R) (decomp : ∀ r : R, ∃ e ∈ E, ∃ g : G, r = e * θ g)
    (eval : G → Γ)
    (fiber : ∀ g : G, g • x = x → eval g ∈ H ∧ ∃ e ∈ E, π (eval g) = e * θ g)
    (action : ∀ r : R, ∃ g : G, g • x = x ∧
        ∀ a ∈ E, r*a*r⁻¹ = π (eval g)*a*(π (eval g))⁻¹)
    (pair : ∀ a ∈ E, ∃ (r : R) (τ : G) (z : X), q τ = 1 ∧ τ • x = x ∧ τ • z = z ∧
      π (eval τ) = r*a*r⁻¹ * θ τ ∧
      ∀ σ : G, q σ = 1 → σ • z = x → π (eval (σ*τ*σ⁻¹)) = θ (σ*τ*σ⁻¹)) :
    H = ⊤ := by
  exact fromPairs two q large xy θ ab H π (kernel closed d) E decomp eval fiber action pair

#print inside
#print projects
#print Estimate
#print Level
#print Separated
#print Blocks
#print double
#check fullImage
#print axioms kernel
#print axioms fullImage
end SmallPoints
