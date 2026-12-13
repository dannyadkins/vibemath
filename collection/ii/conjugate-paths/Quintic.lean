import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Quintic

theorem division {R : Type*} [CommRing R] (x a b : R) :
    x^5 - 2*x - 47 = (x^2 + a*x + b) *
      (x^3 - a*x^2 + (a^2 - b)*x + 2*a*b - a^3) +
      (a^4 - 3*a^2*b + b^2 - 2)*x + a^3*b - 2*a*b^2 - 47 := by ring

theorem factorization {R : Type*} [CommRing R] (x : R) :
    (x-2)*(x-3)*(x-4)*(x^2+9*x+17) - (x^5 - 2*x - 47) =
      19 * (-(2*x^3) + 3*x^2 + 12*x - 19) := by ring

/-- A root of X^5 - 2 X - 47 would give zero. -/
theorem no_root : ∀ a : ZMod 7, a^5 - 2*a - 47 ≠ 0 := by decide

/-- Reducing modulo X^2 + a X + b leaves
    (a^4 - 3 a^2 b + b^2 - 2) X + a^3 b - 2 a b^2 - 47. -/
theorem no_quadratic : ∀ a b : ZMod 7,
    ¬ (a^4 - 3*a^2*b + b^2 - 2 = 0 ∧ a^3*b - 2*a*b^2 - 47 = 0) := by
  set_option maxRecDepth 8000 in
    set_option maxHeartbeats 800000 in decide

theorem mod19 : ∀ x : ZMod 19,
    x^5 - 2*x - 47 = (x-2)*(x-3)*(x-4)*(x^2+9*x+17) ∧
    x^2 + 9*x + 17 ≠ 0 := by decide

theorem valuations :
    (3125 * 47^4 - 8192 : Nat) % 47 = 33 ∧
    (3125 * 47^4 - 8192 : Nat) % 19 = 13 ∧
    (2^5 - 2*2 - 47 : Int) = -19 ∧
    (1^5 - 2*1 - 47 : Int) = -48 := by decide

/-- The arithmetic input in the quintic application is a place for each
coordinate with this valuation pattern. No nonempty subproduct is a square.
The statement allows all elements of the multiplicative group of a field. -/
theorem noSquareProduct {ι G : Type*} [DecidableEq ι] [CommGroup G]
    (x : ι → G) (v : ι → G → ℤ) (add : ∀ i a b, v i (a * b) = v i a + v i b)
    (pattern : ∀ i j, v i (x j) = if i = j then 1 else 0)
    (S : Finset ι) (hne : S.Nonempty) (y : G) : (∏ j ∈ S, x j) ≠ y ^ 2 := by
  obtain ⟨i, hi⟩ := hne
  have eval (T : Finset ι) : v i (∏ j ∈ T, x j) = if i ∈ T then 1 else 0 := by
    induction T using Finset.induction_on with
    | empty =>
      have h := add i 1 1
      rw [one_mul] at h
      simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
      omega
    | @insert j T h ih =>
      rw [Finset.prod_insert h, add, pattern, ih]
      by_cases h' : i = j
      · subst j
        simp [h]
      · simp [h']
  intro he
  have test := eval S
  rw [he, pow_two, add] at test
  simp only [hi, ↓reduceIte] at test
  omega

#print axioms noSquareProduct
#print axioms division
#print axioms factorization
#print axioms no_root
#print axioms no_quadratic
#print axioms mod19
#print axioms valuations
end Quintic
