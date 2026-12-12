import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FermatLocalDegrees
variable {ι : Type*}

/-- Each local contribution repeats its reduced orbit e*f/h times. -/
theorem equalTotals (A B : Finset ι) (w k : ι → ℕ) (h : ℕ)
    (a : ∀ i ∈ A, w i = h*k i) (b : ∀ i ∈ B, w i = h*k i)
    (same : ∑ i ∈ A, k i = ∑ i ∈ B, k i) :
    ∑ i ∈ A, w i = ∑ i ∈ B, w i := by
  rw [Finset.sum_congr rfl a, Finset.sum_congr rfl b, ← Finset.mul_sum,
    ← Finset.mul_sum, same]

variable [DecidableEq ι]

/-- Two nonempty disjoint subsets of a two-element set are singletons. -/
theorem two (S A B : Finset ι) (card : S.card ≤ 2) (a : A ⊆ S) (b : B ⊆ S)
    (ha : A.Nonempty) (hb : B.Nonempty) (ab : Disjoint A B) :
    A.card = 1 ∧ B.card = 1 ∧ A ∪ B = S := by
  have hu : A ∪ B ⊆ S := Finset.union_subset a b
  have e := Finset.card_union_of_disjoint ab
  have f := Finset.card_le_card hu
  have g := Finset.card_pos.mpr ha
  have h := Finset.card_pos.mpr hb
  exact ⟨by omega, by omega, Finset.eq_of_subset_of_card_le hu (by omega)⟩

theorem noThird (S A B C : Finset ι) (full : A ∪ B = S) (c : C ⊆ S)
    (ac : Disjoint A C) (bc : Disjoint B C) : ¬ C.Nonempty := by
  rintro ⟨i, hi⟩
  have h := c hi
  rw [← full] at h
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.disjoint_left.mp ac h hi
  · exact Finset.disjoint_left.mp bc h hi

theorem multipleSix (a b d : ℕ) (size : d = a+b) (same : a=b)
    (three : 3 ∣ a) : 6 ∣ d := by omega

theorem blocks (f e : ℕ) (type : e = 1 ∨ e = 2 ∨ e = 3) :
    (e = 1 ∧ 6*f = 6*(e*f)) ∨ (e = 2 ∧ 6*f = 3*(e*f)) ∨
    (e = 3 ∧ 6*f = 2*(e*f)) := by
  rcases type with rfl|rfl|rfl <;> simp <;> omega

theorem smallPair (p d k h : ℕ)
    (bound : d ≤ p-2) (hp : 10000 < p) (size : d = k+2*h)
    (pair : 2 ≤ h) (evenMass : d+2*h ≤ p+9) :
    k ≤ p-6 ∧ 2+k+2*(2*h-7) < p-2 := by omega

theorem lowerRows (a b c h p : ℕ) (hp : 10000 < p)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hh : h ≤ 3) :
    a-1+(b-1)+(c-1)+2*(2*h-3) < p-2 := by omega

theorem parity (p d k h : ℕ) (hp : p%2 = 1) (large : 11 ≤ p)
    (bound : d ≤ p-2) (size : d = k+2*h) :
    d ≤ p-3 ∨ 0 < k := by omega

#print axioms equalTotals
#print axioms two
#print axioms noThird
#print axioms multipleSix
#print axioms blocks
#print axioms smallPair
#print axioms lowerRows
#print axioms parity
end FermatLocalDegrees
