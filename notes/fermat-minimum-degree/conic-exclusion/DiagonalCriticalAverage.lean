import DiagonalConicSection
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Int.WithZero
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace FermatDiagonalCriticalAverage
open Polynomial
variable {K : Type*} [Field K]

/-- At a critical ratio the rational function defining the section takes
a small scalar times an n-th power, even when the graph is nonmonic. -/
theorem ratio_value (n e : ℕ) (a b c t : K) (bc : b≠0) (cc : c≠0)
    (reg : a*t^e+b≠0) (root : b*t^n=a) :
    c^(n+e)*(1+t^(n+e))^e/(a*t^e+b)^(n+e) =
      (c/b)^e*((a*t^e+b)/c)⁻¹^n := by
  have h : b*(1+t^(n+e))=a*t^e+b := by rw [pow_add,←root]; ring
  rw [show 1+t^(n+e)=(a*t^e+b)/b by field_simp; linear_combination h]
  rw [pow_add c,pow_add (a*t^e+b),inv_div,div_pow,div_pow,div_pow]
  field_simp

/-- At a nonarchimedean place, translating a full set of unit radical
roots loses at most the cutoff and the derivative of the binomial. -/
theorem finite_place_product {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (V : Valuation K Γ₀) (S : Finset K) (ne : S.Nonempty)
    (n : ℕ) (u b c : K) (unit : ∀ r ∈ S, V r=1)
    (split : ∏ r ∈ S, (X-C r : K[X]) = X^n-C u) :
    V c * V (n:K) ≤ ∏ r ∈ S, max (V c) (V (b+r)) := by
  classical
  obtain ⟨r,hr,small⟩ := S.exists_min_image (fun z => V (b+z)) ne
  let P : K[X] := ∏ z ∈ S.erase r, (X-C z)
  have fac : (X-C r)*P=X^n-C u := (Finset.mul_prod_erase S (fun z => X-C z) hr).trans split
  have der := congrArg (fun f : K[X] => f.derivative.eval r) fac
  have val : P.eval r=(n:K)*r^(n-1) := by
    simpa [derivative_mul,derivative_X_pow,mul_comm] using der
  have product : ∏ z ∈ S.erase r, V (r-z) = V (n:K) := by
    have eqn := congrArg V val
    simpa [P,eval_prod,map_prod,unit r hr] using eqn
  have bound : ∏ z ∈ S.erase r, V (r-z) ≤ ∏ z ∈ S.erase r, max (V c) (V (b+z)) := by
    apply Finset.prod_le_prod₀ (fun _ _ => zero_le)
    intro z hz
    have close := V.map_sub (b+r) (b+z)
    rw [show b+r-(b+z)=r-z by ring, max_eq_right (small z (Finset.mem_of_mem_erase hz))] at close
    exact close.trans (le_max_right ..)
  rw [← Finset.mul_prod_erase S (fun z => max (V c) (V (b+z))) hr,← product]
  exact mul_le_mul' (le_max_left ..) bound

#print axioms ratio_value
#print axioms finite_place_product
end FermatDiagonalCriticalAverage
