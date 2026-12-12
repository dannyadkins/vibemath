import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatJetMinors
open Matrix

/-- The factor J is removed only from the polynomial matrix.
    No inversion of the differential operator J is needed. -/
theorem commonFactor {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    [DecidableEq I] (H : Matrix I I R) (J : R) (v : I → R)
    (h : H *ᵥ (J • v) = 0) : (H.det * J) • v = 0 := by
  have eq := congrArg (fun x => H.adjugate *ᵥ x) h
  simpa [mulVec_mulVec, adjugate_mul, smul_mulVec, smul_smul] using eq

variable {K : Type*} [Field K]

/-- One reference vector suffices to determine the correction. -/
theorem calibration {I : Type*} (f g : I → K) (i₀ : I) (hg : g i₀ ≠ 0)
    (ker : ∀ i j a b, a*g i+b*g j = 0 → a*f i+b*f j = 0)
    (i : I) : f i = (f i₀ / g i₀) * g i := by
  have h := ker i i₀ (g i₀) (-g i) (by ring)
  rw [div_mul_eq_mul_div, eq_div_iff hg]
  linear_combination h

theorem actionNine (x y : K) :
    (x+y)^9 - x^9 - y^9 =
    3*x*y*(x+y)*(3*(x^2+x*y+y^2)^3 + (x*y*(x+y))^2) := by ring

/-- Determinant of the matrix on layers 2, 4 and 6 in order six. -/
theorem sixth (a b c d e f g h i s j : K) :
    (a*s)*(d*s*i*s-e*h*s^2)-b*(c*s^2*i*s-e*(f*s^3+g*j^2)) =
    ((a*d-b*c)*i+e*(b*f-a*h))*s^3+b*e*g*j^2 := by ring

theorem critical (v : K) :
    4*(v^2+v+1)^3-27*(v*(v+1))^2 =
    (2*v+1)^2*(v-1)^2*(v+2)^2 := by ring

theorem transverse (i j l r : ℕ) (hl : l ≤ 1) (hr : r ≤ 1)
    (eq : 2*(i+1)+l = 2*(j+1)+r) : i = j ∧ l = r := by omega

theorem bounds (p s : ℕ) (h : 41 ≤ p) (hs : s ≤ 7) (l : ℕ) (hl : l ≤ 1) :
    14 ≤ (p-1)/2-3 ∧ s+1 ≤ p-3-s-l ∧ 15 ≤ p-3-s := by omega

theorem width (p s r h : ℕ)
    (cases : (s = 5 ∧ r = 2 ∧ h = 2 ∧ 53 ≤ p) ∨ (s = 6 ∧ r = 6 ∧ h = 1 ∧ 127 ≤ p) ∨
      (s = 7 ∧ r = 12 ∧ h = 1 ∧ 233 ≤ p)) :
    3*(s+2)+r*(2*(s+1)+h) ≤ p-1 := by
  rcases cases with ⟨rfl,rfl,rfl,hp⟩|⟨rfl,rfl,rfl,hp⟩|⟨rfl,rfl,rfl,hp⟩ <;> omega

#print axioms commonFactor
#print axioms calibration
#print axioms actionNine
#print axioms sixth
#print axioms critical
#print axioms transverse
#print axioms bounds
#print axioms width

end FermatJetMinors
