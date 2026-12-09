import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatCriticalResidues

open MvPolynomial IsLocalRing

private theorem two_values : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Divided differences at two congruent coordinate pairs reduce to partial derivatives. -/
theorem divided_differences_of_map {A k : Type*} [CommRing A] [CommRing k]
    (ρ : A →+* k) (u v : Fin 2 → A)
    (he : ∀ i, ρ (v i) = ρ (u i)) (f : MvPolynomial (Fin 2) A) :
    ∃ a b : A, eval v f - eval u f = (v 0-u 0)*a + (v 1-u 1)*b ∧
      ρ a = ρ (eval u (pderiv 0 f)) ∧
      ρ b = ρ (eval u (pderiv 1 f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, 0, by simp, by simp, by simp⟩
  | add f g hf hg =>
    obtain ⟨a,b,hab,ha,hb⟩ := hf
    obtain ⟨c,d,hcd,hc,hd⟩ := hg
    refine ⟨a+c, b+d, ?_, by simp [ha,hc], by simp [hb,hd]⟩
    simp only [map_add]
    linear_combination hab + hcd
  | mul_X f i ih =>
    obtain ⟨a,b,hab,ha,hb⟩ := ih
    rcases two_values i with rfl | rfl
    · refine ⟨a*v 0 + eval u f, b*v 0, ?_, ?_, ?_⟩
      · simp only [map_mul, eval_X]
        linear_combination (v 0) * hab
      · simp [ha, he, mul_comm, add_comm]
      · simp [hb, he, mul_comm]
    · refine ⟨a*v 1, b*v 1 + eval u f, ?_, ?_, ?_⟩
      · simp only [map_mul, eval_X]
        linear_combination (v 1) * hab
      · simp [ha, he, mul_comm]
      · simp [hb, he, mul_comm, add_comm]

/-- Divided differences at two congruent coordinate pairs reduce to partial derivatives. -/
theorem divided_differences (u v : Fin 2 → R)
    (he : ∀ i, residue R (v i) = residue R (u i)) (f : MvPolynomial (Fin 2) R) :
    ∃ a b : R, eval v f - eval u f = (v 0-u 0)*a + (v 1-u 1)*b ∧
      residue R a = residue R (eval u (pderiv 0 f)) ∧
      residue R b = residue R (eval u (pderiv 1 f)) :=
  divided_differences_of_map (residue R) u v he f

/-- Two solutions of a plane polynomial system with invertible Jacobian cannot
have the same reduction. This remains valid over a ramified common overring. -/
theorem simple_center_unique (f g : MvPolynomial (Fin 2) R) (u v : Fin 2 → R)
    (he : ∀ i, residue R (v i) = residue R (u i))
    (hf : eval v f = eval u f) (hg : eval v g = eval u g)
    (hj : residue R (eval u (pderiv 0 f)*eval u (pderiv 1 g) -
      eval u (pderiv 1 f)*eval u (pderiv 0 g)) ≠ 0) : v = u := by
  obtain ⟨a,b,h,ha,hb⟩ := divided_differences u v he f
  obtain ⟨c,d,k,hc,hd⟩ := divided_differences u v he g
  rw [hf, sub_self] at h
  rw [hg, sub_self] at k
  have unit : IsUnit (a*d-b*c) := by
    apply (residue_ne_zero_iff_isUnit (R := R) _).mp
    simpa only [map_sub, map_mul, ha, hb, hc, hd] using hj
  funext i
  apply sub_eq_zero.mp
  apply unit.mul_right_eq_zero.mp
  rcases two_values i with rfl | rfl
  · linear_combination -d*h + b*k
  · linear_combination c*h - a*k

#print axioms simple_center_unique
end FermatCriticalResidues
