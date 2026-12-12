import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Coleman
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- A congruence isometry is trivial. Finiteness of bounded subsets is the
lattice hypothesis. The conclusion applies also to intermediate lattices. -/
theorem congruence_isometry (B : LinearMap.BilinForm ℝ W)
    (positive : ∀ x : W, x ≠ 0 → 0 < B x x)
    (L : Set W) (finite : ∀ c : ℝ, {x ∈ L | B x x ≤ c}.Finite)
    (a : W → W) (preserve : ∀ x y, B (a x) (a y) = B x y)
    (m : ℕ) (hm : 2 < m)
    (level : ∀ x ∈ L, ∃ y ∈ L, a x - x = (m : ℝ) • y) :
    ∀ x ∈ L, a x = x := by
  intro z hz
  by_contra hmove
  let S := {x ∈ L | B x x ≤ B z z ∧ a x ≠ x}
  have hf : S.Finite := (finite (B z z)).subset (fun x hx => ⟨hx.1,hx.2.1⟩)
  have hn : S.Nonempty := ⟨z,hz,le_rfl,hmove⟩
  obtain ⟨x,hx,hmin⟩ := Set.exists_min_image S (fun x => B x x) hf hn
  obtain ⟨y,hy,hxy⟩ := level x hx.1
  have hny : y ≠ 0 := by
    intro h
    rw [h, smul_zero] at hxy
    exact hx.2.2 (sub_eq_zero.mp hxy)
  have hypos := positive y hny
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hshift : a x = x + (m : ℝ) • y := by rw [← hxy, add_sub_cancel]
  have hmy : a y ≠ y := by
    intro hfix
    have hh := preserve x y
    rw [hfix, hshift, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul] at hh
    nlinarith
  have hpar : B (a x - x) (a x - x) + B (a x + x) (a x + x) = 4 * B x x := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, preserve]
    ring
  have hp : 0 ≤ B (a x + x) (a x + x) := by
    by_cases h : a x + x = 0
    · simp [h]
    · exact (positive _ h).le
  rw [hxy] at hpar
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hpar
  have hsmall : B y y < B x x := by
    have hsq : (4 : ℝ) < (m : ℝ) * m := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hsq hypos]
  have hys : y ∈ S := ⟨hy, hsmall.le.trans hx.2.1, hmy⟩
  exact hsmall.not_ge (hmin y hys)

#print axioms congruence_isometry
end Coleman
