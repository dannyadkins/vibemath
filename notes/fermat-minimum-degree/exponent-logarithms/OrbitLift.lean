import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FermatOrbitLift

/-- Including the cost of any omitted evaluation. -/
def cost (rational : Bool) (s : ℕ) : ℕ :=
  if rational then s-2 else 2*s-3

theorem saving (rat : Bool) (s : ℕ) :
    cost rat s + min (2*s) 3 ≤ 2*s := by
  unfold cost
  split <;> omega

/-- At three or more nodes even the smallest possible savings suffice.
At two nodes the sizes agree by transitivity. -/
theorem torus_cost {ι : Type*} (S : Finset ι) (r : ι → Bool) (v : ι → ℕ)
    (size : 2 ≤ S.card) (pos : ∀ i ∈ S, 1 ≤ v i)
    (pair : S.card=2 → ∀ i ∈ S, 2 ≤ v i) :
    (∑ i ∈ S, cost (r i) (v i)) + 6 ≤ 2 * ∑ i ∈ S, v i := by
  let a := if S.card=2 then 3 else 2
  have aux : 6 ≤ S.card*a := by
    unfold a
    split <;> omega
  have t : ∀ i ∈ S, cost (r i) (v i) + a ≤ 2*v i := by
    intro i hi
    have h := saving (r i) (v i)
    have b := pos i hi
    unfold a
    split
    · rename_i h2
      have e := pair h2 i hi
      omega
    · omega
  have t' := Finset.sum_le_sum t
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at t'
  omega

theorem pad (a b c d e f : ℕ) :
    max a d - 1 + (max b e - 1) + (max c f - 1) ≤
      (a+b+c-1) + (d+e+f-1) := by omega

theorem total (g d M K T : ℕ) (hg : 5 ≤ g) (deg : d ≤ g+2)
    (bound : M ≤ d) (cusp : K ≤ 2*(d-M-1))
    (loss : (M=2 ∧ T=0) ∨ T+6 ≤ 2*M) :
    T+K < 2*g-1 ∧ d+1 < 2*g-1 := by omega

theorem sizes (g M d x : ℕ) (hg : 5 ≤ g) (deg : d ≤ g+2)
    (mass : 2 ≤ M) (orbit : 2*x ≤ M) (bound : M ≤ d) :
    d-M ≤ g ∧ x ≤ g ∧ d+2 ≤ 2*g := by omega

/-- A proper factor in a section of degree p or p-1 gives a
component in the range where the lifting argument applies. -/
theorem smaller (p g a b : ℕ) (hp : p=2*g+1) (split : a+b ≤ p) :
    min a b ≤ g := by omega

variable {K : Type*} [Field K]

/-- A line containing all permutations of a point with distinct
coordinates has equal coefficients. -/
theorem line (x y z a b c : K) (xy : x ≠ y) (xz : x ≠ z)
    (base : a*x+b*y+c*z=0) (s : a*y+b*x+c*z=0)
    (t : a*z+b*y+c*x=0) : a=b ∧ a=c := by
  have u : (a-b)*(x-y)=0 := by linear_combination base - s
  have v : (a-c)*(x-z)=0 := by linear_combination base - t
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (sub_ne_zero.mpr xy)),
    sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr xz))⟩

#print axioms saving
#print axioms torus_cost
#print axioms pad
#print axioms total
#print axioms sizes
#print axioms smaller
#print axioms line
end FermatOrbitLift
