import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Basic

namespace FermatMovingCoefficients

variable {K : Type*} [Field K]

/-- At a critical ratio t, multiply the section value by (t-1)^m.
The numerator on the right is the one tested at finite places. -/
theorem critical_value (a b c t : K) (m : ℕ)
    (ht : t ≠ 1) (h : a * t ^ m = -b) :
    ((t - 1) ^ m) *
      (a * (t / (t - 1)) ^ (m+1) + b * (1 / (t - 1)) ^ (m+1) + c) =
      c * (t - 1) ^ m - b := by
  have h0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  rw [div_pow, div_pow, one_pow, pow_succ t, pow_succ (t-1)]
  field_simp [h0]
  linear_combination t * h

/-- A unit leading derivative at a critical point follows from this identity,
using m >= 1, with m = j+1. -/
theorem second_coefficient (a b t : K) (j : ℕ) (h : a * t ^ (j+1) = -b) :
    t * (a * t ^ j + b) = b * (t - 1) := by
  rw [pow_succ] at h
  linear_combination h

/-- If each positive exponential rate allows counterexamples arbitrarily late,
one can choose a sequence with coefficient-height ratio tending to zero along
the bound 1/(j+1). This is the quantifier step in the threshold theorem. -/
theorem diagonal_witness (Bad : ℕ → ℕ → Prop) (cost : ℕ → ℕ → ℝ)
    (h : ∀ c : ℝ, 0 < c → ∀ N : ℕ, ∃ n ≥ N, ∃ i, Bad n i ∧ cost n i ≤ c * n) :
    ∃ ns is_ : ℕ → ℕ, ∀ j, j+1 ≤ ns j ∧ Bad (ns j) (is_ j) ∧
      cost (ns j) (is_ j) ≤ (1 / ((j : ℝ)+1)) * ns j := by
  have step (j : ℕ) := h (1 / ((j : ℝ)+1)) (by positivity) (j+1)
  choose ns hn is_ hbad hcost using step
  exact ⟨ns, is_, fun j => ⟨hn j, hbad j, hcost j⟩⟩

/-- Power sums of the roots of X² + X + 2. -/
def quadraticTrace : ℕ → ℤ
  | 0 => 2
  | 1 => -1
  | n+2 => -quadraticTrace (n+1) - 2 * quadraticTrace n

/-- The third coefficient is always nonzero for a positive exponent. -/
theorem quadraticTrace_odd (n : ℕ) : quadraticTrace (n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (-quadraticTrace (n+1) - 2 * quadraticTrace n) % 2 = 1
    omega

/-- An integral identity bounds the size of the explicit coefficients. -/
theorem quadraticTrace_bound (n : ℕ) : quadraticTrace n ^ 2 ≤ 4 * (2 : ℤ)^n := by
  have invariant (k : ℕ) : quadraticTrace (k+1)^2 +
      quadraticTrace k * quadraticTrace (k+1) + 2 * quadraticTrace k ^ 2 = 7 * 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      change quadraticTrace (k+2)^2 + quadraticTrace (k+1) * quadraticTrace (k+2) +
        2 * quadraticTrace (k+1)^2 = 7 * 2^(k+1)
      rw [quadraticTrace, pow_succ (2 : ℤ)]
      linear_combination 2 * ih
  nlinarith only [invariant n, sq_nonneg (2 * quadraticTrace (n+1) + quadraticTrace n)]

private theorem trace_at_root {R : Type*} [CommRing R] (u : R)
    (hu : u^2 + u + 2 = 0) (n : ℕ) :
    u^n + (-1-u)^n = (quadraticTrace n : R) := by
  have hv : (-1-u)^2 + (-1-u) + 2 = 0 := by linear_combination hu
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [quadraticTrace]
    ring
  | one => simp [quadraticTrace]
  | more n h0 h1 =>
    have step : u^(n+2) + (-1-u)^(n+2) =
        -(u^(n+1) + (-1-u)^(n+1)) - 2*(u^n + (-1-u)^n) := by
      simp only [pow_succ]
      linear_combination u^n * hu + (-1-u)^n * hv
    rw [step, h1, h0, quadraticTrace]
    push_cast
    ring

open Polynomial in
/-- The explicit quadratic factor at every exponent, in the polynomial ring
over the integers. The three coefficients of the section are 1, (-1)^n,
and -(-1)^n times the power sum. -/
theorem quadratic_factor (n : ℕ) :
    (X^2 + X + 2 : ℤ[X]) ∣
      (1 + X)^n + (-1)^n * X^n - (-1)^n * (quadraticTrace n : ℤ[X]) := by
  let q : ℤ[X] := X^2 + X + 2
  let u := AdjoinRoot.mk q X
  have hu : u^2 + u + 2 = 0 := by
    simpa only [q, u, map_add, map_pow, map_ofNat] using (AdjoinRoot.mk_self (f := q))
  apply (AdjoinRoot.mk_eq_zero (f := q)).mp
  simp only [map_add, map_pow, map_one, map_neg, map_sub, map_mul, map_intCast]
  change (1+u)^n + (-1)^n * u^n - (-1)^n * (quadraticTrace n : AdjoinRoot q) = 0
  have hpow : (-1 : AdjoinRoot q)^n * (-1-u)^n = (1+u)^n := by
    rw [← mul_pow]
    congr 1
    ring
  rw [← hpow, ← trace_at_root u hu n]
  ring

#print axioms quadraticTrace_odd
#print axioms quadraticTrace_bound
#print axioms quadratic_factor
#print axioms critical_value
#print axioms second_coefficient
#print axioms diagonal_witness
end FermatMovingCoefficients
