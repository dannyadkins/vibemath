import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

namespace FermatDepthJump

variable {M : Type*} [AddCommGroup M]

/-- Work on the subgroup at global depth ≥ 4 and local depth ≥ 6.
F5,F6 are global steps, L8 is local. A primitive x spans the possible
one-dimensional failure of injectivity. The subgroup Z is the kernel
of the second descent on the locally divided class. -/
theorem cap_jump (F5 F6 L8 Z : AddSubgroup M) (G : M)
    (one_line : ∀ x : M, x ∉ F5 → ∃ a : ℤ, G - a • x ∈ F5)
    (no_jump_five : F5 ≤ F6) (global_six : F6 ≤ Z)
    (local_eight : L8 ≤ Z) (observed : G ∉ Z) : L8 ≤ F5 := by
  intro x hx
  by_contra hn
  obtain ⟨a, h⟩ := one_line x hn
  have h₁ := global_six (no_jump_five h)
  have h₂ := Z.zsmul_mem (local_eight hx) a
  exact observed (by simpa using Z.add_mem h₁ h₂)

/-- For k=2 the deep class determines the local slope. A nonzero
discrepancy at k=6 rules out global divisibility through six. -/
theorem defect {K : Type*} [Field K] (a b d x y : K) (hb : b ≠ 0)
    (calibration : a+b*d=0) (tested : y-d*x ≠ 0) : a*x+b*y ≠ 0 := by
  intro h
  apply mul_ne_zero hb tested
  linear_combination h - x * calibration

/-- A jump of length at most three starting at 4 cannot introduce
a local depth in any of the three forbidden residue classes. -/
theorem forbidden (n m : ℕ)
    (base : n%36 ≠ 35 ∧ n%36 ≠ 0 ∧ n%36 ≠ 1)
    (jump : m=n ∨ (n%36=4 ∧ n<m ∧ m<n+4)) :
    m%36 ≠ 35 ∧ m%36 ≠ 0 ∧ m%36 ≠ 1 := by
  omega

#print axioms cap_jump
#print axioms defect
#print axioms forbidden

end FermatDepthJump
