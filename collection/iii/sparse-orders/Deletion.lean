import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

namespace Uniformity.Sparse
open Finset

/-- For the graph quotient, a multiple of the first projector preserves the
graph exactly when that multiple annihilates the homomorphism. -/
theorem graph {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : ℕ) :
    (∀ x, ∃ y, (a • x, (0 : B)) = (y, f y)) ↔ ∀ x, a • f x = 0 := by
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    have h1 : a • x = y := congrArg Prod.fst hy
    have h2 : 0 = f y := congrArg Prod.snd hy
    rw [← map_nsmul, h1, ← h2]
  · intro h x
    exact ⟨a • x, Prod.ext rfl (by simp [h x])⟩

/-- Uniform diagonal deletion. For the application small X is X^(ε/2)
and big X is X^ε. Bounding every finite subset bounds the whole sublevel
set. The height cutoffs are chosen once for all X and all stages. -/
theorem commonSet {α : Type*} (height : α → ℝ) (bad : ℕ → Set α)
    (small big : ℝ → ℝ) (C : ℕ → ℝ)
    (pos : ∀ X, 2 ≤ X → 0 ≤ big X)
    (growth : ∀ c : ℝ, ∃ T : ℝ, ∀ X ≥ T, c * small X ≤ big X)
    (bound : ∀ j X, 2 ≤ X → ∀ F : Finset α,
      (∀ x ∈ F, x ∈ bad j ∧ height x ≤ X) → (F.card : ℝ) ≤ C j * small X) :
    ∃ E : Set α, (∀ j, ∃ T, ∀ x ∈ bad j, x ∉ E → height x < T) ∧
      (∀ X, 2 ≤ X → ∀ F : Finset α,
        (∀ x ∈ F, x ∈ E ∧ height x ≤ X) → (F.card : ℝ) ≤ big X) := by
  classical
  choose T hT using fun j : ℕ => growth ((2:ℝ)^(j+1) * C j)
  let E : Set α := {x | ∃ j, x ∈ bad j ∧ T j ≤ height x}
  refine ⟨E, fun j => ⟨T j, ?_⟩, ?_⟩
  · intro x hx h
    exact lt_of_not_ge fun he => h ⟨j,hx,he⟩
  intro X hX F hF
  have stage (x : α) (hx : x ∈ F) : ∃ j, x ∈ bad j ∧ T j ≤ height x := (hF x hx).1
  choose! j hj using stage
  obtain ⟨n, hn⟩ := exists_nat_subset_range (F.image j)
  let A (i : ℕ) := F.filter fun x => x ∈ bad i ∧ T i ≤ height x
  have cover : F ⊆ (range n).biUnion A := by
    intro x hx
    exact mem_biUnion.mpr ⟨j x, hn (mem_image_of_mem j hx), mem_filter.mpr ⟨hx, hj x hx⟩⟩
  have hpos := pos X hX
  have term (i : ℕ) : ((A i).card : ℝ) ≤ (1 / (2:ℝ))^i * (big X / 2) := by
    by_cases ne : (A i).Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨hxF,_,ht⟩ := mem_filter.mp hx
      have h := hT i X (ht.trans (hF x hxF).2)
      have hb := bound i X hX (A i) (by
        intro y hy
        obtain ⟨hyF,hyb,_⟩ := mem_filter.mp hy
        exact ⟨hyb,(hF y hyF).2⟩)
      apply hb.trans
      rw [div_pow, one_pow, one_div, inv_mul_eq_div, div_div]
      rw [le_div_iff₀ (by positivity)]
      rw [pow_succ] at h
      linarith
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.cast_zero]
      positivity
  have hc : F.card ≤ ∑ i ∈ range n, (A i).card :=
    (card_le_card cover).trans card_biUnion_le
  calc
    _ ≤ ∑ i ∈ range n, ((A i).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ i ∈ range n, (1 / (2:ℝ))^i * (big X / 2) := sum_le_sum fun i _ => term i
    _ ≤ big X := by
      rw [← sum_mul]
      nlinarith [sum_geometric_two_le n]

end Uniformity.Sparse

#print axioms Uniformity.Sparse.graph
#print axioms Uniformity.Sparse.commonSet
