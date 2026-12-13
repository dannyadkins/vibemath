import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical, grid and dimension arguments for the support manuscript.
The height bounds and the hypotheses on dimension increments are inputs. -/
namespace Uniformity.Support
open Finset MvPolynomial

/-- Count the boundary only once over each residue place. -/
theorem onePrime {ι : Type*} (s : Finset ι) (e f t : ι → ℕ)
    (he : ∀ i ∈ s, 0 < e i) (ht : ∀ i ∈ s, t i ≤ 1) :
    (∑ i ∈ s, f i * (e i - 1 + t i)) ≤ ∑ i ∈ s, f i * e i := by
  apply Finset.sum_le_sum
  intro i hi
  apply Nat.mul_le_mul_left
  have := he i hi
  have := ht i hi
  omega

/-- Away from the exceptional polynomial assume the normalized
upper bound q on the height sum. This uses the full Cartesian
grid, allowing tuples with repetitions. -/
theorem gridBound {K : Type*} [Field K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (nz : P ≠ 0)
    (S : Finset K) (h : K → ℝ) (a q : ℝ)
    (hmin : ∀ x ∈ S, a ≤ h x)
    (gap : q < (n : ℝ) * a)
    (upper : ∀ x : Fin n → K, (∀ i, x i ∈ S) →
      eval x P ≠ 0 → (∑ i, h (x i)) ≤ q) :
    ∃ i, S.card ≤ P.degreeOf i := by
  classical
  by_contra! H
  apply nz
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => S) H
  intro x hx
  by_contra he
  have lb : (n : ℝ) * a ≤ ∑ i, h (x i) := by
    calc
      _ = ∑ _i : Fin n, a := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hmin _ (hx i)
  exact (not_lt_of_ge (lb.trans (upper x hx he))) gap

/-- A level with exponent 6 in the Legendre formula uses seven
coordinates. The error A can include both the height comparison
and the constant from the product inequality. -/
theorem sevenGap (R A : ℝ) (h : 100*A < R) (hp : 0 ≤ A) :
    R + A < (1 - 1/14 : ℝ) * 7 * (R/6 - A) := by
  linarith

/-- Nonincreasing positive increments imply exactly full
generic fibered-power dimension after a finite prefix. -/
theorem dimensionGrowth (d : ℕ → ℕ)
    (nonzero : ∀ i, d i < d (i+1))
    (submod : ∀ i, d (i+2) + d i ≤ 2*d (i+1)) :
    ∃ b r : ℕ, 0 < r ∧ ∀ n, d (b+n) = d b + n*r := by
  classical
  let P : ℕ → Prop := fun s => ∃ i, d (i+1) - d i = s
  have hex : ∃ s, P s := ⟨_, 0, rfl⟩
  let r := Nat.find hex
  obtain ⟨b,hb⟩ := (show P r from Nat.find_spec hex)
  have least (i : ℕ) : r ≤ d (i+1) - d i := Nat.find_min' hex ⟨i,rfl⟩
  have steady (n : ℕ) : d (b+n+1) - d (b+n) = r := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      change d (b+n+2) - d (b+n+1) = r
      have h1 : r ≤ d (b+n+2) - d (b+n+1) := least (b+n+1)
      have h2 := submod (b+n)
      have h3 := nonzero (b+n)
      omega
  refine ⟨b,r,by have := nonzero b; omega,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := steady n
    have hp := nonzero (b+n)
    change d (b+n+1) = d b + (n+1)*r
    rw [Nat.succ_mul]
    omega

#print axioms onePrime
#print axioms gridBound
#print axioms sevenGap
#print axioms dimensionGrowth
end Uniformity.Support
