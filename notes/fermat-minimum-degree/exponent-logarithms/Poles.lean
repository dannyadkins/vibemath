import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatPoles

open Polynomial

variable {K ι : Type*} [Field K]

/-- The equation at a quotient parameter after clearing denominators. -/
def Sampled (s : Finset ι) (points : Finset K) (f : ι → K[X]) (c : ι → K) :=
  ∀ u ∈ points, ∑ i ∈ s, c i * (f i).eval u = 0

/-- After clearing the common poles the test on the sampled quotients
is a polynomial identity. -/
theorem identity {s : Finset ι} {points : Finset K} {f : ι → K[X]} {c : ι → K}
    {d : ℕ} (deg : ∀ i ∈ s, (f i).natDegree ≤ d) (size : d < points.card)
    (van : Sampled s points f c) : ∑ i ∈ s, c i • f i = 0 := by
  classical
  have h : (∑ i ∈ s, c i • f i).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans (deg i hi)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ points _ (h.trans_lt size)
  intro u hu
  simpa only [eval_finsetSum, smul_eq_C_mul, eval_mul, eval_C] using van u hu

/-- A highest pole, tested after clearing all poles by a linear functional
on numerators. This also applies with extra lower-order correction columns. -/
theorem highest {s : Finset ι} {points : Finset K} {f : ι → K[X]} {c : ι → K}
    {d : ℕ} (deg : ∀ i ∈ s, (f i).natDegree ≤ d) (size : d < points.card)
    (van : Sampled s points f c) {i : ι} (hi : i ∈ s)
    (L : K[X] →ₗ[K] K) (lead : L (f i) ≠ 0)
    (other : ∀ j ∈ s, j ≠ i → c j ≠ 0 → L (f j) = 0) : c i = 0 := by
  classical
  have eq := congrArg L (identity deg size van)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at eq
  rw [Finset.sum_eq_single_of_mem i hi] at eq
  · exact (mul_eq_zero.mp eq).resolve_right lead
  · intro j hj hji
    by_cases hc : c j = 0
    · simp [hc]
    · rw [other j hj hji hc, mul_zero]

/-- Distinct positive orders at each pole give a triangular family.
The test may leave the columns outside 'active' for a second equation. -/
theorem eliminate {s active : Finset ι} {points : Finset K}
    {f : ι → K[X]} {c : ι → K} {d : ℕ}
    (deg : ∀ i ∈ s, (f i).natDegree ≤ d) (size : d < points.card)
    (van : Sampled s points f c) (subset : active ⊆ s)
    (order : ι → ℕ) (L : ι → K[X] →ₗ[K] K)
    (lead : ∀ i ∈ active, L i (f i) ≠ 0)
    (other : ∀ i ∈ active, ∀ j ∈ s, j ≠ i →
      (j ∈ active → order j ≤ order i) → L i (f j) = 0) :
    ∀ i ∈ active, c i = 0 := by
  classical
  intro a ha
  by_contra h
  let u := active.filter (fun i => c i ≠ 0)
  have ne : u.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, h⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image u order ne
  obtain ⟨hia, hn⟩ := Finset.mem_filter.mp hi
  apply hn
  apply highest deg size van (subset hia) (L i) (lead i hia)
  intro j hj hji hc
  exact other i hia j hj hji fun hja => hmax j (Finset.mem_filter.mpr ⟨hja,hc⟩)

theorem split_count (p x y z h : ℕ) (gt : 11 ≤ p)
    (cost : x+y+z+2*h ≤ p-8) :
    x+y+(z-1)+2*(h-1) < p-4 ∧ 4 < p-4 := by omega

theorem nonsplit_count (p x y z h : ℕ) (gt : 11 ≤ p)
    (cost : x+y+z+2*h ≤ p-6) (small : h ≤ 4) :
    (x-1)+(y-1)+(z-1)+2*(2*h-3) < p-2 ∧ 4 < p-2 := by omega

theorem lower_order (p m a j : ℕ) (gap : m+2 ≤ p)
    (pos : 1 ≤ j) (eq : a+j*(p-m) ≤ m) : a+j < m := by
  have h := Nat.mul_le_mul_left j (show 2 ≤ p-m by omega)
  omega

/-- A term from the binomial series with index n ≤ j/2.
Here loss bounds P times the valuation of n!. -/
theorem tame_precision (g l j n loss : ℕ) (depth : g+2 ≤ l)
    (twice : 2*n ≤ j) (fact : loss ≤ n) :
    2*(n*(2*g)+loss)+3*j ≤ 2*(j*l) := by
  have h₁ := Nat.mul_le_mul_right g twice
  have h₂ := Nat.mul_le_mul_left j depth
  nlinarith only [h₁, h₂, twice, fact]

#print axioms eliminate
#print axioms split_count
#print axioms nonsplit_count
#print axioms lower_order
#print axioms tame_precision

end FermatPoles
