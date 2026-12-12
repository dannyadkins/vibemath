import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FermatHigherComparison

variable {K : Type*} [Field K]

/-- The order-eight extra term vanishes on classes with zero second evaluation. -/
theorem cochain_cancel (x y z a b c e half : K) (he : e=0) :
    -x*a - y*b - z*c + half*x^2*e = -(x*a+y*b+z*c) := by
  rw [he]
  ring

/-- Multiplying the two truncated exponentials through degree seven.
The variable a rescales the degree-six monomial by the chosen half. -/
theorem triangular (a x y z h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ : K)
    (ha : 2*a=1) :
    let v₃ := h₃+x*h₀
    let v₄ := h₄+x*h₁
    let v₅ := h₅+x*h₂+y*h₀
    let v₆ := h₆+x*h₃+y*h₁+a*x^2*h₀
    let v₇ := h₇+x*h₄+y*h₂+z*h₀+a*x^2*h₁
    v₃-x*h₀=h₃ ∧ v₄-x*h₁=h₄ ∧ v₅-x*h₂-y*h₀=h₅ ∧
    v₆-x*v₃-y*h₁+a*x^2*h₀=h₆ ∧
    v₇-x*v₄-y*h₂-z*h₀+a*x^2*h₁=h₇ := by
  dsimp
  refine ⟨by ring, by ring, by ring, ?_, ?_⟩
  · linear_combination x^2*h₀ * ha
  · linear_combination x^2*h₁ * ha

/-- Local counterpart of the cochain cancellation. -/
theorem local_cancel (x y z half h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
    v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : K) (second : h₁*v₀+h₀*v₁=0) :
    (h₇+x*h₄+y*h₂+z*h₀+half*x^2*h₁)*v₀ +
    (h₆+x*h₃+y*h₁+half*x^2*h₀)*v₁ +
    (h₅+x*h₂+y*h₀)*v₂ + (h₄+x*h₁)*v₃ + (h₃+x*h₀)*v₄ +
    h₂*v₅ + h₁*v₆ + h₀*v₇ =
    (h₇*v₀+h₆*v₁+h₅*v₂+h₄*v₃+h₃*v₄+h₂*v₅+h₁*v₆+h₀*v₇) +
    x*(h₄*v₀+h₃*v₁+h₂*v₂+h₁*v₃+h₀*v₄) +
    y*(h₂*v₀+h₁*v₁+h₀*v₂) + z*h₀*v₀ := by
  linear_combination half*x^2 * second

theorem last_two (a b s x y : K) (first : y=s*x) :
    a*y+b*x=0*y+(b+s*a)*x := by
  rw [first]
  ring

theorem precision (g k n : ℕ) (hg : 74 ≤ g) (hk : k ≤ 6) (hn : n ≤ 8) :
    2*g+1 < 3*(g-14) ∧ 2*g+1 < (2*g-k-n+1)+(g-16) ∧
    2*g+1 < 2*(2*g-k-n) := by omega

theorem residue311 : (6*6 + 7*241 + 7*30 + 7*109) % 311 = 208 := by decide +kernel

#print axioms cochain_cancel
#print axioms triangular
#print axioms local_cancel
#print axioms last_two
#print axioms precision
#print axioms residue311

end FermatHigherComparison
