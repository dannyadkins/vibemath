import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Operations

namespace Marked
variable {K A G : Type*} [Field K] [Ring A] [Algebra K A]

/-- An intertwiner of left loop translations fixing the marked unit is multiplicative
    if the orbit spans. The new translation factors need not be specified in advance. -/
theorem product (T : A →ₗ[K] A) (u : G → A)
    (spans : Submodule.span K (Set.range u) = ⊤)
    (one : T 1 = 1)
    (transport : ∀ g : G, ∃ v : A, ∀ x, T (u g * x) = v * T x)
    (x y : A) : T (x * y) = T x * T y := by
  have h : x ∈ Submodule.span K (Set.range u) := by rw [spans]; trivial
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    obtain ⟨v, hv⟩ := transport g
    have e := hv 1
    rw [one, mul_one, mul_one] at e
    rw [hv, e]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_mul, map_add, ha, hb]
  | smul c a _ ha => simp only [smul_mul_assoc, map_smul, ha]

/-- A derivation vanishing on the first two positive layers raises the power
    filtration by at least two. No splitting of the filtration is required. -/
theorem rise (D : A →ₗ[K] A) (leibniz : ∀ x y, D (x*y) = D x*y + x*D y)
    (I : Submodule K A) (low : ∀ x ∈ I, D x ∈ I ^ 3)
    (n : ℕ) (x : A) (hx : x ∈ I ^ (n+1)) : D x ∈ I ^ (n+1+2) := by
  induction n generalizing x with
  | zero =>
    rw [pow_one] at hx
    exact low x hx
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [leibniz]
      apply Submodule.add_mem
      · have h := Submodule.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at h
        exact h
      · have h := Submodule.mul_mem_mul ha (low b hb)
        rw [← pow_add] at h
        exact h
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- Right translation cancels even for noncommutative word series. -/
theorem cancel [Group G] (u v a : G) : (u * a) * (v * a)⁻¹ = u * v⁻¹ := by
  simp [mul_assoc]

#print axioms product
#print axioms rise
#print axioms cancel
end Marked
