import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-! Algebraic parts of the labelled-orbit argument. The analytic
identity theorem and the Cartan fixed-point statement are inputs. -/
namespace Uniformity.Orbit

section Actions
variable {G X : Type*} [Group G] [MulAction G X]

/-- A transitive subgroup lets one choose the label on which
a conjugated inertia element acts nontrivially, preserving
membership in the tested subgroup. -/
theorem chooseLabel (J : Subgroup G) (x : X)
    (htrans : ∀ y : X, ∃ j ∈ J, j • x = y)
    (γ u : G) (hmem : u⁻¹ * γ * u ∈ J)
    {y : X} (hm : (u⁻¹ * γ * u) • y ≠ y) :
    ∃ j ∈ J, (u*j)⁻¹ * γ * (u*j) ∈ J ∧
      ((u*j)⁻¹ * γ * (u*j)) • x ≠ x := by
  obtain ⟨j,hj,he⟩ := htrans y
  refine ⟨j,hj,?_⟩
  have hid : (u*j)⁻¹ * γ * (u*j) = j⁻¹ * ((u⁻¹ * γ * u) * j) := by group
  rw [hid]
  refine ⟨J.mul_mem (J.inv_mem hj) (J.mul_mem hmem hj), ?_⟩
  intro ha
  rw [mul_smul, mul_smul, he] at ha
  apply hm
  rw [← he] at ha
  have hh := congrArg (fun z : X => j • z) ha
  simpa [he] using hh

/-- The actual permutation image over a constant quotient
is computed by intersecting with its kernel. -/
theorem kernelOrbit {K D : Type*} [Group K] [Group D]
    (s : K →* G) (q : G →* D)
    (x : X) (ht : ∀ y, ∃ k : K, q (s k) = 1 ∧ s k • x = y) :
    ∀ y, ∃ j ∈ s.range ⊓ q.ker, j • x = y := by
  intro y
  obtain ⟨k,hk,hky⟩ := ht y
  exact ⟨s k,⟨⟨k,rfl⟩,hk⟩,hky⟩
end Actions

/-- The first projection need only be invariant under the stabilizer
of the entire ordered tuple. No full independence of projections is
used. The uniqueness assumption is the Cartan isotropy assertion. -/
theorem incomingPoint {G X Y : Type*} [Group G] [MulAction G X]
    (C : Subgroup G) (h : X) (π : X → Y) (a : G)
    (orbit : ∃ s ∈ C, a • h = s • h)
    (uniq : ∀ z, (∃ s ∈ C, z = s • h) →
      (∀ c ∈ C, c • h = h → π (c • z) = π z) → π z = π h)
    (inter : ∀ c ∈ C, ∀ z, π ((a*c*a⁻¹) • z) = π (c • z)) :
    π (a • h) = π h := by
  apply uniq _ orbit
  intro c hc he
  rw [← inter c hc]
  simp only [mul_smul, inv_smul_smul, he]

/-- Cost of a toric place under extension. -/
theorem relativeCost (e δ : ℕ) (h : e-1 ≤ δ) : e ≤ δ + 1 := by omega

#print axioms chooseLabel
#print axioms kernelOrbit
#print axioms incomingPoint
#print axioms relativeCost
end Uniformity.Orbit
