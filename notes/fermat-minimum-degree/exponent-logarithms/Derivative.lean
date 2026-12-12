import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatDerivative

open Polynomial

variable {K G ι : Type*} [Field K]

/-- Passing to the quotient by the polynomial sample space. The input
'detect' is the arithmetic assertion that a character of the given weight
vanishing on the local test element is zero. -/
theorem interpolate [Group G] (S : Submodule K (ι → K))
    (f : G → ι → K) (τ : G)
    (defect : ∀ σ γ, f (σ*γ) - (f σ + f γ) ∈ S)
    (localTest : f τ ∈ S)
    (detect : ∀ L : (ι → K) →ₗ[K] K, (∀ v ∈ S, L v = 0) →
       (∀ σ γ, L (f (σ*γ)) = L (f σ) + L (f γ)) →
       L (f τ) = 0 → ∀ σ, L (f σ) = 0) :
    ∀ L : (ι → K) →ₗ[K] K, (∀ v ∈ S, L v = 0) → ∀ σ, L (f σ) = 0 := by
  intro L h
  apply detect L h _ (h _ localTest)
  intro σ γ
  simpa only [map_sub, map_add, sub_eq_zero] using h _ (defect σ γ)

/-- Extract the derivative of a single term in the error of additivity. -/
theorem one_factor (a b : K[X]) (ha : a.eval 0 = 0) :
    (derivative (a*b)).eval 0 = (derivative a).eval 0 * b.eval 0 := by
  simp [derivative_mul, ha]

/-- Every error with at least two action factors disappears. -/
theorem several_factors (a b c : K[X]) (ha : a.eval 0 = 0) (hb : b.eval 0 = 0) :
    (derivative (a*b*c)).eval 0 = 0 := by
  simp [derivative_mul, ha, hb]

theorem torsion_pair (x y e f : K) (flip : e+f = -1) :
    -(e*x*y+f*y*x)=x*y := by linear_combination -x*y*flip

theorem comparison (x y e r b : K) (eq : -e-r=b) :
    -(r*x*y) - e*x*y = b*x*y := by linear_combination x*y*eq

/-- The averaged graph retains the linear term. Every higher surviving
term has index at least p. -/
theorem average_precision (p l h loss : ℕ) (hl : p ≤ l)
    (hh : 3 ≤ h) (hd : loss+1 ≤ l) : p+loss < l*h := by
  have hv := Nat.mul_le_mul_left l hh
  omega

/-- The two successive trace bounds and final multiplication by the
power of the uniformizer. All differences are written without truncation. -/
theorem trace_precision (g N n j l : ℕ)
    (size : N+3 ≤ g) (hn : n ≤ N) (hj : j ≤ N) :
    j+1 < g-1 ∧ (g-1+l)-(l+1) = g-2 ∧
    g-2 ≤ 2*g-(j+1) ∧ 2*g+1 < (2*g+1-n)+(g-2) := by omega

/-- In a line of congruence solutions with a simple orbit, a nonempty
solution below p/2 in every coordinate has a positive integral multiplier. -/
theorem lift_multiple {p t a b : ℕ} (ht : 2*t < p)
    (ha : a < p) (hb : b = 1 ∨ b = 2)
    (h : a % p = (t*b) % p) : a = t*b := by
  have hsmall : t*b < p := by rcases hb with rfl|rfl <;> omega
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hsmall] at h

#print axioms interpolate
#print axioms one_factor
#print axioms several_factors
#print axioms torsion_pair
#print axioms comparison
#print axioms average_precision
#print axioms trace_precision
#print axioms lift_multiple

end FermatDerivative
